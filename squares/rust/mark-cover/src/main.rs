use clap::{Parser, Subcommand};
use std::fs::{self, File};
use std::io::{BufReader, BufWriter};
use std::path::PathBuf;
use std::time::Instant;

use mark_cover::cert::{Certificate, Part2Cert, Part3Cert};
use mark_cover::export_lean::{build_lean_export, emit_lean_n42_module};
use mark_cover::geom::{default_angle_bins, default_q_for_k, GeomTable, DEFAULT_K};
use mark_cover::marks::{
    compute_canonical_orbits, default_marks_for_n, default_n42_marks, discover_symmetries,
    load_marks_file, parse_side_to_half_ticks, N42_HALF_BOARD, N42_UNIT,
};
use mark_cover::part1::{find_own_radius_and_prove_part1, prove_part1, verify_part1};
use mark_cover::solver::{mine_all_orbits, probe_orbits};
use mark_cover::verify::{verify_certificate, verify_cores_batch};

#[derive(Parser)]
#[command(
    name = "mark-cover",
    about = "Exact-arithmetic mark-cover prover (K=128/K=256), independent raw-ray verifier, and Lean 4 exporter"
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
        /// Number of angle bins K (4..=256; default 128, or 256 with --features k256).
        #[arg(long, default_value_t = DEFAULT_K)]
        k: usize,
        /// Weierstrass grid denominator Q (default 2000 for K<=128, 4000 for K>128).
        #[arg(long)]
        q: Option<i64>,
    },
    /// Generate a 3-part mark-cover certificate for arbitrary (n, L, own_radius, marks, K, Q).
    Prove {
        /// Number of unit squares n.
        #[arg(long)]
        n: usize,
        /// Board side length L as exact rational ("139/20") or exact decimal ("6.955").
        #[arg(long = "L", alias = "side")]
        side: String,
        /// Output path for the JSON certificate.
        #[arg(long)]
        out: PathBuf,
        /// Integer tick scale U (unit square side = U ticks).
        #[arg(long, default_value_t = N42_UNIT)]
        unit: i64,
        /// Optional explicit own-mark covering radius in ticks (auto-found if omitted).
        #[arg(long)]
        own_radius: Option<i64>,
        /// Optional path to custom marks file (`x y` per line; ticks or decimals).
        #[arg(long)]
        marks_file: Option<PathBuf>,
        /// Number of angle bins K (4..=256; e.g. 128 or 256).
        #[arg(long, default_value_t = DEFAULT_K)]
        k: usize,
        /// Weierstrass grid denominator Q (default 2000 for K<=128, 4000 for K>128).
        #[arg(long)]
        q: Option<i64>,
        /// Denominator qT for Part 1 rational angle partition (power of 2).
        #[arg(long, default_value_t = 8192)]
        qt: i64,
        /// Optional explicit anchor stride override (for benchmarking).
        #[arg(long)]
        anchor_stride: Option<usize>,
        /// Immediately run independent raw-ray verification after generating the certificate.
        #[arg(long)]
        verify: bool,
    },
    /// Stratified orbit benchmark & feasibility probe for arbitrary (n, L, K, Q).
    Probe {
        /// Number of unit squares n.
        #[arg(long)]
        n: usize,
        /// Board side length L as exact rational ("139/20") or exact decimal ("6.965").
        #[arg(long = "L", alias = "side")]
        side: String,
        /// Integer tick scale U.
        #[arg(long, default_value_t = N42_UNIT)]
        unit: i64,
        /// Optional explicit own-mark covering radius in ticks (auto-found if omitted).
        #[arg(long)]
        own_radius: Option<i64>,
        /// Optional path to custom marks file.
        #[arg(long)]
        marks_file: Option<PathBuf>,
        /// Number of angle bins K (4..=256; e.g. 128 or 256).
        #[arg(long, default_value_t = DEFAULT_K)]
        k: usize,
        /// Weierstrass grid denominator Q.
        #[arg(long)]
        q: Option<i64>,
        /// Denominator qT for Part 1 rational angle partition.
        #[arg(long, default_value_t = 8192)]
        qt: i64,
        /// Number of evenly-stratified canonical orbits to probe (ignored if --stride is set).
        #[arg(long, default_value_t = 20)]
        count: usize,
        /// Optional explicit orbit sampling stride.
        #[arg(long)]
        stride: Option<usize>,
        /// Optional explicit comma-separated hole mark indices (e.g. "0,1,2") to probe a single orbit.
        #[arg(long)]
        holes: Option<String>,
        /// Maximum portfolio stage (1..=4).
        #[arg(long, default_value_t = 4)]
        max_stage: usize,
        /// Optional explicit anchor stride override (e.g. 4 or 8 for K=256).
        #[arg(long)]
        anchor_stride: Option<usize>,
        /// Independently raw-ray verify every solved core in the probe and report verify timings.
        #[arg(long)]
        verify: bool,
    },
    /// Check exact Part 1 mark-cover feasibility and find tightest own_radius for (n, L).
    CheckCover {
        /// Number of unit squares n.
        #[arg(long)]
        n: usize,
        /// Board side length L as exact rational or exact decimal.
        #[arg(long = "L", alias = "side")]
        side: String,
        /// Integer tick scale U.
        #[arg(long, default_value_t = N42_UNIT)]
        unit: i64,
        /// Optional explicit own-mark covering radius in ticks (auto-found if omitted).
        #[arg(long)]
        own_radius: Option<i64>,
        /// Optional path to custom marks file.
        #[arg(long)]
        marks_file: Option<PathBuf>,
        /// Denominator qT for Part 1 rational angle partition.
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

fn resolve_marks(
    n: usize,
    unit: i64,
    half_board: i64,
    marks_file: Option<&PathBuf>,
) -> Result<Vec<[i64; 2]>, String> {
    match marks_file {
        Some(p) => load_marks_file(p, unit),
        None => default_marks_for_n(n, unit, half_board),
    }
}

fn main() {
    let cli = Cli::parse();
    let res = match cli.cmd {
        Command::ProveN42 {
            out,
            own_radius,
            qt,
            k,
            q,
        } => cmd_prove_n42(out, own_radius, qt, k, q),
        Command::Prove {
            n,
            side,
            out,
            unit,
            own_radius,
            marks_file,
            k,
            q,
            qt,
            anchor_stride,
            verify,
        } => cmd_prove(
            n,
            side,
            out,
            unit,
            own_radius,
            marks_file,
            k,
            q,
            qt,
            anchor_stride,
            verify,
        ),
        Command::Probe {
            n,
            side,
            unit,
            own_radius,
            marks_file,
            k,
            q,
            qt,
            count,
            stride,
            holes,
            max_stage,
            anchor_stride,
            verify,
        } => cmd_probe(
            n,
            side,
            unit,
            own_radius,
            marks_file,
            k,
            q,
            qt,
            count,
            stride,
            holes,
            max_stage,
            anchor_stride,
            verify,
        ),
        Command::CheckCover {
            n,
            side,
            unit,
            own_radius,
            marks_file,
            qt,
        } => cmd_check_cover(n, side, unit, own_radius, marks_file, qt),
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

fn cmd_prove_n42(
    out: PathBuf,
    own_radius: i64,
    qt: i64,
    k: usize,
    q_opt: Option<i64>,
) -> Result<(), String> {
    let t_total = Instant::now();
    let marks = default_n42_marks();
    let n = 42usize;
    let k_holes = marks.len() - n;
    let q = q_opt.unwrap_or_else(|| default_q_for_k(k));

    eprintln!("=== mark-cover: prove-n42 (L = 69/10 = 6.90, K = {k}, Q = {q}) ===");
    eprintln!(
        "Parameters: n={n}, M={}, UNIT={}, H={}, R={} ({:.6} U), qT={qt}",
        marks.len(),
        N42_UNIT,
        N42_HALF_BOARD,
        own_radius,
        own_radius as f64 / N42_UNIT as f64
    );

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

    let t3 = Instant::now();
    eprintln!("\n[Part 3] Building exact Weierstrass K={k}, Q={q} geometry tables...");
    let angle_bins = default_angle_bins(k, q);
    let geom = GeomTable::build(&angle_bins, N42_UNIT, N42_HALF_BOARD, own_radius)?;
    eprintln!(
        "[Part 3] Geometry tables ready in {:.2}s (anchor_stride={}, n_anchors={}). Mining UNSAT cores...",
        t3.elapsed().as_secs_f64(),
        geom.anchor_stride,
        geom.n_anchors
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

#[allow(clippy::too_many_arguments)]
fn cmd_prove(
    n: usize,
    side: String,
    out: PathBuf,
    unit: i64,
    own_radius_opt: Option<i64>,
    marks_file: Option<PathBuf>,
    k: usize,
    q_opt: Option<i64>,
    qt: i64,
    anchor_stride: Option<usize>,
    run_verify: bool,
) -> Result<(), String> {
    let t_total = Instant::now();
    let half_board = parse_side_to_half_ticks(&side, unit)?;
    let marks = resolve_marks(n, unit, half_board, marks_file.as_ref())?;
    if marks.len() <= n {
        return Err(format!("mark count {} must exceed n={n}", marks.len()));
    }
    let k_holes = marks.len() - n;
    let q = q_opt.unwrap_or_else(|| default_q_for_k(k));

    eprintln!(
        "=== mark-cover: prove (n={n}, L={side} = {:.6}, M={}, K={k}, Q={q}) ===",
        (2.0 * half_board as f64) / (unit as f64),
        marks.len()
    );

    let t1 = Instant::now();
    let (own_radius, part1) = match own_radius_opt {
        Some(r) => {
            let p1 = prove_part1(&marks, unit, half_board, r, qt)?;
            verify_part1(&marks, unit, half_board, r, &p1)?;
            (r, p1)
        }
        None => find_own_radius_and_prove_part1(&marks, unit, half_board, qt)?,
    };
    let p1_slices: usize = part1.intervals.iter().map(|i| i.slices.len()).sum();
    eprintln!(
        "[Part 1] OK: R={} ({:.6} U), qT={}, {} intervals, {} slices in {:.2}s.",
        own_radius,
        own_radius as f64 / unit as f64,
        part1.qt,
        part1.intervals.len(),
        p1_slices,
        t1.elapsed().as_secs_f64()
    );

    let t2 = Instant::now();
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

    let t3 = Instant::now();
    let angle_bins = default_angle_bins(k, q);
    let geom =
        GeomTable::build_with_anchor_stride(&angle_bins, unit, half_board, own_radius, anchor_stride)?;
    eprintln!(
        "[Part 3] Geometry K={k}, Q={q}, anchor_stride={}, n_anchors={}, n_coarse={} ready in {:.2}s.",
        geom.anchor_stride,
        geom.n_anchors,
        geom.n_coarse,
        t3.elapsed().as_secs_f64()
    );

    let cores = mine_all_orbits(&marks, n, &geom, &symmetries, &orbits)?;
    let total_leaves: usize = cores.iter().map(|c| c.tree.count_leaves()).sum();
    let max_depth: usize = cores.iter().map(|c| c.tree.max_depth()).max().unwrap_or(0);
    eprintln!(
        "[Part 3] OK: {} unique cores, {} total leaves (avg {:.2}), max depth {} in {:.2}s.",
        cores.len(),
        total_leaves,
        total_leaves as f64 / cores.len().max(1) as f64,
        max_depth,
        t3.elapsed().as_secs_f64()
    );

    let cert = Certificate {
        version: 1,
        n,
        unit,
        half_board,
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

    if run_verify {
        eprintln!("\n[Verify] Running independent zero-shortcut raw-ray verifier...");
        let rep = verify_certificate(&cert)?;
        println!(
            "VERIFICATION PASSED (0 errors): P1={:.2}s, P2={:.2}s, P3={:.2}s ({} cores, {} leaves, max_depth={}), total={:.2}s",
            rep.part1_secs,
            rep.part2_secs,
            rep.part3_secs,
            rep.part3_cores,
            rep.part3_leaves,
            rep.part3_max_depth,
            rep.total_secs
        );
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn cmd_probe(
    n: usize,
    side: String,
    unit: i64,
    own_radius_opt: Option<i64>,
    marks_file: Option<PathBuf>,
    k: usize,
    q_opt: Option<i64>,
    qt: i64,
    count: usize,
    stride_opt: Option<usize>,
    holes_opt: Option<String>,
    max_stage: usize,
    anchor_stride: Option<usize>,
    run_verify: bool,
) -> Result<(), String> {
    let half_board = parse_side_to_half_ticks(&side, unit)?;
    let marks = resolve_marks(n, unit, half_board, marks_file.as_ref())?;
    if marks.len() <= n {
        return Err(format!("mark count {} must exceed n={n}", marks.len()));
    }
    let k_holes = marks.len() - n;
    let q = q_opt.unwrap_or_else(|| default_q_for_k(k));

    let t1 = Instant::now();
    let (own_radius, part1) = match own_radius_opt {
        Some(r) => {
            let p1 = prove_part1(&marks, unit, half_board, r, qt)?;
            verify_part1(&marks, unit, half_board, r, &p1)?;
            (r, p1)
        }
        None => find_own_radius_and_prove_part1(&marks, unit, half_board, qt)?,
    };
    let p1_secs = t1.elapsed().as_secs_f64();
    let p1_slices: usize = part1.intervals.iter().map(|i| i.slices.len()).sum();

    let symmetries = discover_symmetries(&marks);
    let (num_subsets, orbits) = compute_canonical_orbits(marks.len(), k_holes, &symmetries);

    let sample_orbits: Vec<u64> = if let Some(ref hs) = holes_opt {
        let mut mask = 0u64;
        for tok in hs.split(',') {
            let idx: usize = tok
                .trim()
                .parse()
                .map_err(|_| format!("invalid hole index '{tok}'"))?;
            if idx >= marks.len() {
                return Err(format!("hole index {idx} out of range 0..{}", marks.len()));
            }
            mask |= 1u64 << idx;
        }
        vec![mask]
    } else if let Some(s) = stride_opt {
        orbits.iter().step_by(s.max(1)).copied().collect()
    } else {
        let m = count.min(orbits.len()).max(1);
        if m == orbits.len() {
            orbits.clone()
        } else {
            (0..m)
                .map(|i| orbits[(i * orbits.len()) / m])
                .collect()
        }
    };

    let t_geom = Instant::now();
    let angle_bins = default_angle_bins(k, q);
    let geom =
        GeomTable::build_with_anchor_stride(&angle_bins, unit, half_board, own_radius, anchor_stride)?;
    let geom_secs = t_geom.elapsed().as_secs_f64();

    println!(
        "=== PROBE n={n}, L={side} ({:.6}), M={}, |G|={}, C({},{})={}, orbits={} ===",
        (2.0 * half_board as f64) / (unit as f64),
        marks.len(),
        symmetries.len(),
        marks.len(),
        k_holes,
        num_subsets,
        orbits.len()
    );
    println!(
        "  Part 1: R={} ({:.6} U), qT={}, {} intervals, {} slices ({:.2}s)",
        own_radius,
        own_radius as f64 / unit as f64,
        part1.qt,
        part1.intervals.len(),
        p1_slices,
        p1_secs
    );
    println!(
        "  Geom:   K={k}, Q={q}, anchor_stride={}, n_anchors={}, n_coarse={}, n_chunks={} ({:.2}s)",
        geom.anchor_stride, geom.n_anchors, geom.n_coarse, geom.n_chunks, geom_secs
    );

    let summary = probe_orbits(&marks, &geom, &sample_orbits, max_stage);
    let rate = summary.tested as f64 / summary.solve_secs.max(1e-6);
    let proj_solve_secs = (orbits.len() as f64) / rate.max(1e-9);
    let avg_leaves = summary.total_leaves as f64 / summary.solved.max(1) as f64;

    println!(
        "  Solve:  {}/{} solved ({} failed) in {:.2}s (precomp {:.2}s) | {:.3} orb/s | stages [S0={}, S1={}, S2={}, S3={}, S4={}]",
        summary.solved,
        summary.tested,
        summary.failed_masks.len(),
        summary.solve_secs,
        summary.precomp_secs,
        rate,
        summary.stage_counts[0],
        summary.stage_counts[1],
        summary.stage_counts[2],
        summary.stage_counts[3],
        summary.stage_counts[4],
    );
    println!(
        "  Trees:  total_leaves={}, avg_leaves={:.2}, max_leaves={}, max_depth={}",
        summary.total_leaves, avg_leaves, summary.max_leaves, summary.max_depth
    );
    println!(
        "  Proj:   full {}-orbit solve ETA = {:.1}s ({:.2} min / {:.2} hr) at current thread count",
        orbits.len(),
        proj_solve_secs,
        proj_solve_secs / 60.0,
        proj_solve_secs / 3600.0
    );
    if !summary.failed_masks.is_empty() {
        println!("  Failed hole masks (up to 5): {:?}", &summary.failed_masks[..summary.failed_masks.len().min(5)]);
    }

    if run_verify && !summary.cores.is_empty() {
        let (v_leaves, v_depth, v_secs) = verify_cores_batch(
            &summary.cores,
            &marks,
            &angle_bins,
            unit,
            half_board,
            own_radius,
        )?;
        let v_rate = summary.cores.len() as f64 / v_secs.max(1e-6);
        let proj_v_secs = (orbits.len() as f64) / v_rate.max(1e-9);
        println!(
            "  Verify: {}/{} PASSED (0 errors), {} leaves, max_depth={} in {:.2}s ({:.3} orb/s, {:.1} leaves/s)",
            summary.cores.len(),
            summary.cores.len(),
            v_leaves,
            v_depth,
            v_secs,
            v_rate,
            v_leaves as f64 / v_secs.max(1e-6)
        );
        println!(
            "  Proj-V: full {}-orbit verify ETA = {:.1}s ({:.2} min / {:.2} hr) at current thread count",
            orbits.len(),
            proj_v_secs,
            proj_v_secs / 60.0,
            proj_v_secs / 3600.0
        );
    }

    Ok(())
}

fn cmd_check_cover(
    n: usize,
    side: String,
    unit: i64,
    own_radius_opt: Option<i64>,
    marks_file: Option<PathBuf>,
    qt: i64,
) -> Result<(), String> {
    let half_board = parse_side_to_half_ticks(&side, unit)?;
    let marks = resolve_marks(n, unit, half_board, marks_file.as_ref())?;
    let k_holes = marks.len().checked_sub(n).ok_or("marks.len() < n")?;
    let syms = discover_symmetries(&marks);
    let (num_subsets, orbits) = compute_canonical_orbits(marks.len(), k_holes, &syms);

    let t0 = Instant::now();
    let (r, p1) = match own_radius_opt {
        Some(r) => {
            let p1 = prove_part1(&marks, unit, half_board, r, qt)?;
            verify_part1(&marks, unit, half_board, r, &p1)?;
            (r, p1)
        }
        None => find_own_radius_and_prove_part1(&marks, unit, half_board, qt)?,
    };
    let slices: usize = p1.intervals.iter().map(|i| i.slices.len()).sum();
    println!(
        "COVER VERIFIED: n={n}, L={side} ({:.6}), M={}, |G|={}, C({},{})={}, orbits={}",
        (2.0 * half_board as f64) / (unit as f64),
        marks.len(),
        syms.len(),
        marks.len(),
        k_holes,
        num_subsets,
        orbits.len()
    );
    println!(
        "  R={} ({:.6} U), qT={}, intervals={}, slices={}, time={:.2}s",
        r,
        r as f64 / unit as f64,
        p1.qt,
        p1.intervals.len(),
        slices,
        t0.elapsed().as_secs_f64()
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
        "  n = {}, M = {}, L = {}/{} = {:.6}, R = {} ({:.6} U), K = {}, Q = {}",
        cert.n,
        cert.marks.len(),
        2 * cert.half_board,
        cert.unit,
        (2.0 * cert.half_board as f64) / (cert.unit as f64),
        cert.own_radius,
        cert.own_radius as f64 / cert.unit as f64,
        cert.angle_bins.k,
        cert.angle_bins.q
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
