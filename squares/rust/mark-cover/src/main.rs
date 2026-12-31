use clap::{Parser, Subcommand};
use std::fs::{self, File};
use std::io::{BufReader, BufWriter};
use std::path::PathBuf;
use std::time::Instant;

use mark_cover::cert::{Certificate, Part2Cert, Part3Cert};
use mark_cover::export_lean::{build_lean_export, emit_lean_n42_module};
use mark_cover::geom::{default_angle_bins, GeomTable, DEFAULT_K, DEFAULT_Q};
use mark_cover::marks::{
    compute_canonical_orbits, default_n42_marks, discover_symmetries, N42_HALF_BOARD, N42_UNIT,
};
use mark_cover::part1::{prove_part1, verify_part1};
use mark_cover::solver::mine_all_orbits;
use mark_cover::verify::verify_certificate;

#[derive(Parser)]
#[command(
    name = "mark-cover",
    about = "Exact-arithmetic mark-cover prover, independent verifier, and Lean 4 exporter"
)]
struct Cli {
    #[command(subcommand)]
    cmd: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Generate a brand-new n = 42, L = 69/10 = 6.90 3-part mark-cover certificate from scratch.
    ProveN42 {
        /// Output path for the JSON certificate.
        #[arg(long)]
        out: PathBuf,
        /// Own-mark covering radius in ticks (must satisfy 2 * own_radius < 4_000_000).
        #[arg(long, default_value_t = 1_972_000)]
        own_radius: i64,
        /// Denominator qT for Part 1 rational angle partition (power of 2).
        #[arg(long, default_value_t = 8192)]
        qt: i64,
    },
    /// Independently verify a mark-cover certificate in exact arithmetic (zero float decisions).
    Verify {
        /// Path to the JSON certificate to verify.
        cert: PathBuf,
        /// Optional single core ID to verify (for targeted diagnostics).
        #[arg(long)]
        core: Option<usize>,
    },
    /// Export verified Part 1 & Part 2 witness data for Lean 4 formalization.
    ExportLean {
        /// Path to the verified JSON certificate.
        cert: PathBuf,
        /// Output path for lean_export.json.
        #[arg(long)]
        out: PathBuf,
        /// Optional output path for the generated Lean 4 module (e.g. Squares/Cases/N42.lean).
        #[arg(long)]
        lean_out: Option<PathBuf>,
    },
    /// Re-prove Part 1 (exact strip cover) and Part 2 (D4 symmetries & orbits) for a certificate.
    ProveParts12 {
        /// Input JSON certificate containing marks, parameters, and Part 3 cores.
        cert: PathBuf,
        /// Output JSON certificate with freshly proved Part 1 & Part 2.
        #[arg(long)]
        out: PathBuf,
        /// Denominator qT for Part 1 rational angle partition (power of 2).
        #[arg(long, default_value_t = 8192)]
        qt: i64,
    },
    /// Print detailed summary statistics of a JSON certificate.
    Stats {
        /// Path to the JSON certificate.
        cert: PathBuf,
    },
}

fn load_cert(path: &PathBuf) -> Result<Certificate, String> {
    let file = File::open(path).map_err(|e| format!("failed to open {}: {e}", path.display()))?;
    let reader = BufReader::new(file);
    serde_json::from_reader(reader).map_err(|e| format!("failed to parse JSON: {e}"))
}

fn main() {
    let cli = Cli::parse();
    let res = match cli.cmd {
        Command::ProveN42 {
            out,
            own_radius,
            qt,
        } => cmd_prove_n42(out, own_radius, qt),
        Command::Verify { cert, core } => cmd_verify(cert, core),
        Command::ExportLean {
            cert,
            out,
            lean_out,
        } => cmd_export_lean(cert, out, lean_out),
        Command::ProveParts12 { cert, out, qt } => cmd_prove_parts12(cert, out, qt),
        Command::Stats { cert } => cmd_stats(cert),
    };
    if let Err(err) = res {
        eprintln!("ERROR: {err}");
        std::process::exit(1);
    }
}

fn cmd_prove_n42(out: PathBuf, own_radius: i64, qt: i64) -> Result<(), String> {
    let t_total = Instant::now();
    let marks = default_n42_marks();
    let n = 42usize;
    let k_holes = marks.len() - n;

    eprintln!("=== mark-cover: prove-n42 (L = 69/10 = 6.90) ===");
    eprintln!(
        "Parameters: n={n}, M={}, UNIT={}, H={}, R={} ({:.6} U), qT={qt}",
        marks.len(),
        N42_UNIT,
        N42_HALF_BOARD,
        own_radius,
        own_radius as f64 / N42_UNIT as f64
    );

    // Part 1: Exact BigRational strip-sweep cover over [0, 1]
    let t1 = Instant::now();
    eprintln!("\n[Part 1] Proving exact strip-sweep mark cover on [0, 1]...");
    let part1 = prove_part1(&marks, N42_UNIT, N42_HALF_BOARD, own_radius, qt)?;
    let p1_slices = verify_part1(&marks, N42_UNIT, N42_HALF_BOARD, own_radius, &part1)?;
    eprintln!(
        "[Part 1] OK: {} intervals, {} slices in {:.2}s.",
        part1.intervals.len(),
        p1_slices,
        t1.elapsed().as_secs_f64()
    );

    // Part 2: Exact D4 symmetry & orbit reduction
    let t2 = Instant::now();
    eprintln!("\n[Part 2] Discovering exact D4 symmetries and canonical orbits...");
    let symmetries = discover_symmetries(&marks);
    let (num_subsets, orbits) = compute_canonical_orbits(marks.len(), k_holes, &symmetries);
    eprintln!(
        "[Part 2] OK: |G|={} ({:?}), C({},{})={}, {} canonical orbits in {:.3}s.",
        symmetries.len(),
        symmetries.iter().map(|s| s.name.as_str()).collect::<Vec<_>>(),
        marks.len(),
        k_holes,
        num_subsets,
        orbits.len(),
        t2.elapsed().as_secs_f64()
    );

    // Part 3: Exact-integer branch-and-bound core mining
    let t3 = Instant::now();
    eprintln!("\n[Part 3] Building exact Weierstrass K={DEFAULT_K}, Q={DEFAULT_Q} geometry tables...");
    let angle_bins = default_angle_bins(DEFAULT_K, DEFAULT_Q);
    let geom = GeomTable::build(&angle_bins, N42_UNIT, N42_HALF_BOARD, own_radius)?;
    eprintln!(
        "[Part 3] Geometry tables ready in {:.2}s. Mining UNSAT cores...",
        t3.elapsed().as_secs_f64()
    );

    let cores = mine_all_orbits(&marks, n, &geom, &symmetries, &orbits)?;
    let total_leaves: usize = cores.iter().map(|c| c.tree.count_leaves()).sum();
    let max_depth: usize = cores.iter().map(|c| c.tree.max_depth()).max().unwrap_or(0);
    eprintln!(
        "[Part 3] OK: {} unique cores, {} total leaves, max depth {} in {:.2}s.",
        cores.len(),
        total_leaves,
        max_depth,
        t3.elapsed().as_secs_f64()
    );

    let cert = Certificate {
        version: 1,
        n,
        unit: N42_UNIT,
        half_board: N42_HALF_BOARD,
        own_radius,
        marks,
        angle_bins,
        part1,
        part2: Part2Cert {
            symmetries,
            num_subsets,
            num_orbits: orbits.len(),
        },
        part3: Part3Cert { cores },
    };

    if let Some(parent) = out.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
    }
    let file =
        File::create(&out).map_err(|e| format!("failed to create {}: {e}", out.display()))?;
    let writer = BufWriter::new(file);
    serde_json::to_writer(writer, &cert)
        .map_err(|e| format!("failed to serialize certificate: {e}"))?;

    let bytes = fs::metadata(&out).map(|m| m.len()).unwrap_or(0);
    eprintln!(
        "\nWrote {} ({:.2} MB) in total {:.2}s.",
        out.display(),
        bytes as f64 / (1024.0 * 1024.0),
        t_total.elapsed().as_secs_f64()
    );
    Ok(())
}

fn cmd_verify(path: PathBuf, single_core: Option<usize>) -> Result<(), String> {
    eprintln!("=== mark-cover: independent exact verifier ===");
    eprintln!("Loading {}...", path.display());
    let cert = load_cert(&path)?;
    eprintln!(
        "Loaded: n={}, M={}, L={}/{} ({:.6}), R={} ({:.6} U), K={}",
        cert.n,
        cert.marks.len(),
        2 * cert.half_board,
        cert.unit,
        (2.0 * cert.half_board as f64) / (cert.unit as f64),
        cert.own_radius,
        cert.own_radius as f64 / cert.unit as f64,
        cert.angle_bins.k
    );

    if let Some(cid) = single_core {
        let t0 = Instant::now();
        let c = cert
            .part3
            .cores
            .iter()
            .find(|c| c.id == cid)
            .ok_or_else(|| format!("core id {cid} not found"))?;
        let (leaves, depth) = mark_cover::verify::verify_single_core(
            c,
            &cert.marks,
            &cert.angle_bins,
            cert.unit,
            cert.half_board,
            cert.own_radius,
        )?;
        println!(
            "Core {cid} VERIFIED: {leaves} leaves, max depth {depth} ({:.2}s)",
            t0.elapsed().as_secs_f64()
        );
        return Ok(());
    }

    let rep = verify_certificate(&cert)?;
    println!("VERIFICATION PASSED (0 errors)!");
    println!(
        "  Part 1 (exact BigRational cover): {} intervals, {} slices ({:.2}s)",
        rep.part1_intervals, rep.part1_slices, rep.part1_secs
    );
    println!(
        "  Part 2 (exhaustive subsets):      {} subsets, {} orbits ({:.2}s)",
        rep.part2_subsets, rep.part2_orbits, rep.part2_secs
    );
    println!(
        "  Part 3 (raw-ray exact replay):    {} cores, {} leaves, max depth {} ({:.2}s)",
        rep.part3_cores, rep.part3_leaves, rep.part3_max_depth, rep.part3_secs
    );
    println!("  Total verification time:          {:.2}s", rep.total_secs);
    Ok(())
}

fn cmd_export_lean(
    cert_path: PathBuf,
    out: PathBuf,
    lean_out: Option<PathBuf>,
) -> Result<(), String> {
    let t0 = Instant::now();
    eprintln!("=== mark-cover: export-lean ===");
    let cert = load_cert(&cert_path)?;
    let export = build_lean_export(&cert)?;

    if let Some(parent) = out.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
    }
    let file =
        File::create(&out).map_err(|e| format!("failed to create {}: {e}", out.display()))?;
    let writer = BufWriter::new(file);
    serde_json::to_writer(writer, &export)
        .map_err(|e| format!("failed to serialize lean_export.json: {e}"))?;

    let bytes = fs::metadata(&out).map(|m| m.len()).unwrap_or(0);
    let rot_slices: usize = export.rot_intervals.iter().map(|i| i.slices.len()).sum();
    let stream_tokens: usize = export.subset_chunks.iter().map(|c| c.stream.len()).sum();
    println!(
        "Exported {} ({:.2} KB): Part1-Rot qT={} ({} intervals / {} slices), {} symmetries, {} cores, {} subset chunks ({} stream tokens) ({:.2}s)",
        out.display(),
        bytes as f64 / 1024.0,
        export.qt,
        export.rot_intervals.len(),
        rot_slices,
        export.lean_syms.len(),
        export.cores.len(),
        export.subset_chunks.len(),
        stream_tokens,
        t0.elapsed().as_secs_f64()
    );

    if let Some(lean_path) = lean_out {
        if let Some(parent) = lean_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
        }
        let lean_src = emit_lean_n42_module(&export);
        fs::write(&lean_path, &lean_src)
            .map_err(|e| format!("failed to write {}: {e}", lean_path.display()))?;
        println!(
            "Wrote Lean 4 module {} ({:.2} KB, {} lines)",
            lean_path.display(),
            lean_src.len() as f64 / 1024.0,
            lean_src.lines().count()
        );
    }
    Ok(())
}

fn cmd_prove_parts12(cert_path: PathBuf, out: PathBuf, qt: i64) -> Result<(), String> {
    let t0 = Instant::now();
    let mut cert = load_cert(&cert_path)?;
    eprintln!(
        "=== mark-cover: prove-parts12 (n={}, M={}, R={}, qT={qt}) ===",
        cert.n,
        cert.marks.len(),
        cert.own_radius
    );
    let t1 = Instant::now();
    let part1 = prove_part1(&cert.marks, cert.unit, cert.half_board, cert.own_radius, qt)?;
    let slices = verify_part1(
        &cert.marks,
        cert.unit,
        cert.half_board,
        cert.own_radius,
        &part1,
    )?;
    eprintln!(
        "[Part 1] OK: {} intervals, {} slices in {:.2}s.",
        part1.intervals.len(),
        slices,
        t1.elapsed().as_secs_f64()
    );
    let symmetries = discover_symmetries(&cert.marks);
    let k_holes = cert.marks.len() - cert.n;
    let (num_subsets, orbits) = compute_canonical_orbits(cert.marks.len(), k_holes, &symmetries);
    eprintln!(
        "[Part 2] OK: |G|={} ({:?}), C({},{})={}, {} canonical orbits.",
        symmetries.len(),
        symmetries.iter().map(|s| s.name.as_str()).collect::<Vec<_>>(),
        cert.marks.len(),
        k_holes,
        num_subsets,
        orbits.len()
    );
    cert.part1 = part1;
    cert.part2 = Part2Cert {
        symmetries,
        num_subsets,
        num_orbits: orbits.len(),
    };
    if let Some(parent) = out.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
    }
    let file =
        File::create(&out).map_err(|e| format!("failed to create {}: {e}", out.display()))?;
    let writer = BufWriter::new(file);
    serde_json::to_writer(writer, &cert)
        .map_err(|e| format!("failed to serialize certificate: {e}"))?;
    let bytes = fs::metadata(&out).map(|m| m.len()).unwrap_or(0);
    eprintln!(
        "Wrote {} ({:.2} MB) in {:.2}s.",
        out.display(),
        bytes as f64 / (1024.0 * 1024.0),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn cmd_stats(path: PathBuf) -> Result<(), String> {
    let cert = load_cert(&path)?;
    let slices: usize = cert.part1.intervals.iter().map(|i| i.slices.len()).sum();
    let total_leaves: usize = cert.part3.cores.iter().map(|c| c.tree.count_leaves()).sum();
    let max_depth: usize = cert
        .part3
        .cores
        .iter()
        .map(|c| c.tree.max_depth())
        .max()
        .unwrap_or(0);
    let min_core = cert
        .part3
        .cores
        .iter()
        .map(|c| c.marks.len())
        .min()
        .unwrap_or(0);
    let max_core = cert
        .part3
        .cores
        .iter()
        .map(|c| c.marks.len())
        .max()
        .unwrap_or(0);
    let avg_core = if cert.part3.cores.is_empty() {
        0.0
    } else {
        cert.part3.cores.iter().map(|c| c.marks.len()).sum::<usize>() as f64
            / cert.part3.cores.len() as f64
    };
    println!("Certificate stats: {}", path.display());
    println!(
        "  n = {}, M = {}, L = {}/{} = {:.6}, R = {} ({:.6} U)",
        cert.n,
        cert.marks.len(),
        2 * cert.half_board,
        cert.unit,
        (2.0 * cert.half_board as f64) / (cert.unit as f64),
        cert.own_radius,
        cert.own_radius as f64 / cert.unit as f64
    );
    println!(
        "  Part 1: qT = {}, {} intervals, {} slices",
        cert.part1.qt,
        cert.part1.intervals.len(),
        slices
    );
    println!(
        "  Part 2: |G| = {}, {} subsets, {} canonical orbits",
        cert.part2.symmetries.len(),
        cert.part2.num_subsets,
        cert.part2.num_orbits
    );
    println!(
        "  Part 3: {} unique cores (size min={}, avg={:.1}, max={}), {} total leaves, max depth {}",
        cert.part3.cores.len(),
        min_core,
        avg_core,
        max_core,
        total_leaves,
        max_depth
    );
    Ok(())
}
