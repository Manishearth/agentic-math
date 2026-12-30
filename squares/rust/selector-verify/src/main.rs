//! CLI entrypoint for the zero-trust directional-selector verifier.
//!
//! Usage:
//!   `selector-verify verify <path/to/witness.json> [--max-depth N] [--threads N] [--json]`

use num_traits::ToPrimitive;
use selector_verify::fixed::SCALE;
use selector_verify::verify::VerifyConfig;
use selector_verify::verify_witness;
use selector_verify::witness::SelectorWitness;
use serde::Serialize;
use std::env;
use std::process;

#[derive(Serialize)]
struct SlabJson {
    name: String,
    root_boxes: u64,
    verified_boxes: u64,
    pruned_outside_domain: u64,
    max_depth: u32,
    uncovered_count: usize,
    elapsed_secs: f64,
}

#[derive(Serialize)]
struct ReportJson<'a> {
    witness_path: &'a str,
    n: u64,
    side_num: u64,
    side_den: u64,
    threshold_num: u64,
    threshold_den: u64,
    total_mass: String,
    target_mass: String,
    margin: String,
    segment_count: usize,
    nonzero_shift_segments: usize,
    passed: bool,
    total_verified_boxes: u64,
    total_pruned_boxes: u64,
    max_depth: u32,
    total_uncovered: usize,
    elapsed_secs: f64,
    slabs: Vec<SlabJson>,
}

fn print_usage() {
    eprintln!("Usage:");
    eprintln!("  selector-verify verify <witness.json> [--max-depth <N>] [--threads <N>] [--json]");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 || args[1] != "verify" {
        print_usage();
        process::exit(2);
    }

    let witness_path = &args[2];
    let mut cfg = VerifyConfig {
        verbose: true,
        ..VerifyConfig::default()
    };
    let mut threads: Option<usize> = None;
    let mut json_output = false;

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--max-depth" => {
                if i + 1 >= args.len() {
                    eprintln!("Error: --max-depth requires a value");
                    process::exit(2);
                }
                cfg.max_depth = args[i + 1].parse().unwrap_or_else(|_| {
                    eprintln!("Error: invalid --max-depth value '{}'", args[i + 1]);
                    process::exit(2);
                });
                i += 2;
            }
            "--threads" => {
                if i + 1 >= args.len() {
                    eprintln!("Error: --threads requires a value");
                    process::exit(2);
                }
                let n: usize = args[i + 1].parse().unwrap_or_else(|_| {
                    eprintln!("Error: invalid --threads value '{}'", args[i + 1]);
                    process::exit(2);
                });
                if n == 0 {
                    eprintln!("Error: --threads must be >= 1");
                    process::exit(2);
                }
                threads = Some(n);
                i += 2;
            }
            "--json" => {
                json_output = true;
                i += 1;
            }
            other => {
                eprintln!("Error: unrecognized argument '{other}'");
                print_usage();
                process::exit(2);
            }
        }
    }

    if json_output {
        cfg.verbose = false;
    }

    if let Some(n) = threads {
        if let Err(e) = rayon::ThreadPoolBuilder::new().num_threads(n).build_global() {
            eprintln!("Error: failed to configure Rayon thread pool ({n} threads): {e}");
            process::exit(2);
        }
    }

    let witness = match SelectorWitness::from_json_file(witness_path) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("LOAD FAILED: {e}");
            process::exit(1);
        }
    };

    if !json_output {
        println!("=== Directional-Selector Square-Packing Lower-Bound Verifier ===");
        println!("Witness file : {witness_path}");
        println!(
            "Target claim : s({}) >= {}/{} ({:.12})",
            witness.n,
            witness.side_num,
            witness.side_den,
            (witness.side_num as f64) / (witness.side_den as f64)
        );
        println!("Max B&B depth: {}", cfg.max_depth);
        println!("Fixed-point  : exact i128, SCALE = 2^40 = {SCALE}");
        println!();
    }

    let res = match verify_witness(&witness, cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("VERIFICATION FAILED: {e}");
            process::exit(1);
        }
    };

    let m = &res.mass;
    let cov = &res.coverage;

    if json_output {
        let report = ReportJson {
            witness_path,
            n: witness.n,
            side_num: witness.side_num,
            side_den: witness.side_den,
            threshold_num: witness.threshold_num,
            threshold_den: witness.threshold_den,
            total_mass: m.total_mass.to_string(),
            target_mass: m.target_mass.to_string(),
            margin: m.margin.to_string(),
            segment_count: m.segment_count,
            nonzero_shift_segments: m.nonzero_shift_segments,
            passed: cov.passed,
            total_verified_boxes: cov.total_verified_boxes,
            total_pruned_boxes: cov.total_pruned_boxes,
            max_depth: cov.max_depth,
            total_uncovered: cov.total_uncovered,
            elapsed_secs: cov.elapsed.as_secs_f64(),
            slabs: cov
                .slabs
                .iter()
                .map(|s| SlabJson {
                    name: s.name.clone(),
                    root_boxes: s.root_boxes,
                    verified_boxes: s.verified_boxes,
                    pruned_outside_domain: s.pruned_outside_domain,
                    max_depth: s.max_depth,
                    uncovered_count: s.uncovered.len(),
                    elapsed_secs: s.elapsed.as_secs_f64(),
                })
                .collect(),
        };
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("failed to serialize JSON report")
        );
        process::exit(if cov.passed { 0 } else { 1 });
    }

    println!("[1/2] Exact BigRational Mass Check: PASS");
    println!(
        "  Segments        : {} total ({} with non-zero 14-ray shifts)",
        m.segment_count, m.nonzero_shift_segments
    );
    println!(
        "  Threshold       : {} ({:.12})",
        m.threshold,
        m.threshold.to_f64().unwrap_or(f64::NAN)
    );
    println!(
        "  Exact total mass: {} ({:.12})",
        m.total_mass,
        m.total_mass.to_f64().unwrap_or(f64::NAN)
    );
    println!(
        "  Target n*theta  : {} ({:.12})",
        m.target_mass,
        m.target_mass.to_f64().unwrap_or(f64::NAN)
    );
    println!(
        "  Exact margin    : {} ({:.12})",
        m.margin,
        m.margin.to_f64().unwrap_or(f64::NAN)
    );
    println!();

    let cov = &res.coverage;
    println!("[2/2] Exact 3D Adaptive 8-Corner Concave B&B Verification:");
    for slab in &cov.slabs {
        let status = if slab.uncovered.is_empty() { "PASS" } else { "FAIL" };
        println!(
            "  [{status}] {:<36} | roots: {:>7} | verified: {:>9} | pruned: {:>6} | max_depth: {:>2} | uncovered: {:>2} | {:.3}s",
            slab.name,
            slab.root_boxes,
            slab.verified_boxes,
            slab.pruned_outside_domain,
            slab.max_depth,
            slab.uncovered.len(),
            slab.elapsed.as_secs_f64()
        );
        for u in &slab.uncovered {
            let denom = (u.weight_scale_den as f64) * (SCALE as f64);
            let sf = SCALE as f64;
            println!(
                "         UNCOVERED at depth {}: best_lb={:.9} < threshold={:.9} | t=[{:.6}, {:.6}] x=[{:.6}+{:.4}t, {:.6}+{:.4}t] y=[{:.6}+{:.4}t, {:.6}+{:.4}t]",
                u.depth,
                (u.best_min_acc as f64) / denom,
                (u.threshold_acc as f64) / denom,
                (u.bx.t0_s as f64) / sf,
                (u.bx.t1_s as f64) / sf,
                (u.bx.x.a0 as f64) / sf,
                (u.bx.x.b0 as f64) / sf,
                (u.bx.x.a1 as f64) / sf,
                (u.bx.x.b1 as f64) / sf,
                (u.bx.y.a0 as f64) / sf,
                (u.bx.y.b0 as f64) / sf,
                (u.bx.y.a1 as f64) / sf,
                (u.bx.y.b1 as f64) / sf,
            );
        }
    }
    println!();
    println!("Summary:");
    println!("  Total verified boxes : {}", cov.total_verified_boxes);
    println!("  Total pruned boxes   : {}", cov.total_pruned_boxes);
    println!("  Global max B&B depth : {}", cov.max_depth);
    println!("  Total uncovered boxes: {}", cov.total_uncovered);
    println!("  Wall-clock runtime   : {:.3}s", cov.elapsed.as_secs_f64());

    if cov.passed {
        println!();
        println!(
            "VERDICT: VERIFIED — s({}) >= {}/{} ({:.12}) holds with 0 uncovered boxes.",
            witness.n,
            witness.side_num,
            witness.side_den,
            (witness.side_num as f64) / (witness.side_den as f64)
        );
        process::exit(0);
    } else {
        println!();
        println!("VERDICT: REJECTED — {} uncovered box(es) remain.", cov.total_uncovered);
        process::exit(1);
    }
}
