//! Clean witness schema and exact arbitrary-precision (`BigRational`) mass validation.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use std::fs::File;
use std::io::BufReader;
use std::path::Path;

/// A single horizontal directional-selector segment in the fundamental family.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SegmentWitness {
    /// Height numerator (`h = h_num / coord_denom`).
    pub h_num: i64,
    /// Left endpoint numerator (`a = a_num / coord_denom`).
    pub a_num: i64,
    /// Right endpoint numerator (`b = b_num / coord_denom`).
    pub b_num: i64,
    /// Positive-quadrant 7-ray shifts for `(8,1), (4,1), (2,1), (1,1), (1,2), (1,4), (1,8)`,
    /// each divided by `shift_denom`.
    pub f_pos: [i32; 7],
    /// Negative-quadrant 7-ray shifts for `(-8,1), (-4,1), (-2,1), (-1,1), (-1,2), (-1,4), (-1,8)`,
    /// each divided by `shift_denom`.
    pub f_neg: [i32; 7],
    /// Non-negative weight numerator (`w = weight_num / weight_denom`).
    pub weight_num: u64,
}

impl SegmentWitness {
    /// True iff all 14 directional ray shifts are zero (pure point-measure segment).
    #[inline]
    pub fn is_zero_shift(&self) -> bool {
        self.f_pos.iter().all(|&x| x == 0) && self.f_neg.iter().all(|&x| x == 0)
    }
}

/// Complete directional-selector lower-bound witness for `s(n) >= side_num / side_den`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SelectorWitness {
    /// Optional schema identifier string.
    #[serde(default)]
    pub schema: String,
    /// Number of unit squares (`n`).
    pub n: u64,
    /// Container side-length numerator (`L = side_num / side_den`).
    pub side_num: u64,
    /// Container side-length denominator.
    pub side_den: u64,
    /// Per-square coverage threshold numerator (`theta = threshold_num / threshold_den`).
    pub threshold_num: u64,
    /// Per-square coverage threshold denominator.
    pub threshold_den: u64,
    /// Common denominator `U` for all segment heights `h` and endpoints `a, b`.
    pub coord_denom: u64,
    /// Common denominator `W` for all segment weights `w`.
    pub weight_denom: u64,
    /// Common denominator `F` for all 14-ray shifts `f_pos, f_neg`.
    pub shift_denom: u64,
    /// Fundamental-family horizontal segments (orbit expanded by all 8 elements of `D_4`).
    pub segments: Vec<SegmentWitness>,
}

/// Exact arbitrary-precision result of the structural and total-mass checks.
#[derive(Debug, Clone)]
pub struct MassCheckReport {
    pub n: u64,
    pub side_length: BigRational,
    pub threshold: BigRational,
    pub total_mass: BigRational,
    pub target_mass: BigRational,
    pub margin: BigRational,
    pub segment_count: usize,
    pub nonzero_shift_segments: usize,
}

impl SelectorWitness {
    /// Load and parse a witness JSON file from disk.
    pub fn from_json_file<P: AsRef<Path>>(path: P) -> Result<Self, String> {
        let file = File::open(path.as_ref())
            .map_err(|e| format!("failed to open {}: {}", path.as_ref().display(), e))?;
        let reader = BufReader::new(file);
        serde_json::from_reader(reader)
            .map_err(|e| format!("failed to parse witness JSON: {}", e))
    }

    /// Perform exact arbitrary-precision structural and total-mass validation:
    /// - `n >= 1`, `L > 0`, `threshold > 0`, all denominators `> 0`,
    /// - for every segment `a_i < b_i` and `w_i >= 0`,
    /// - strictly `8 * sum_i w_i * (b_i - a_i) < n * threshold`.
    pub fn check_mass_exact(&self) -> Result<MassCheckReport, String> {
        if self.n == 0 {
            return Err("invalid witness: n must be >= 1".to_string());
        }
        if self.side_num == 0 || self.side_den == 0 {
            return Err("invalid witness: side_num and side_den must be > 0".to_string());
        }
        if self.threshold_num == 0 || self.threshold_den == 0 {
            return Err("invalid witness: threshold_num and threshold_den must be > 0".to_string());
        }
        if self.coord_denom == 0 || self.weight_denom == 0 || self.shift_denom == 0 {
            return Err("invalid witness: coord_denom, weight_denom, shift_denom must be > 0".to_string());
        }
        if self.segments.is_empty() {
            return Err("invalid witness: segments list is empty".to_string());
        }

        let side_length = BigRational::new(BigInt::from(self.side_num), BigInt::from(self.side_den));
        if side_length <= BigRational::from_integer(BigInt::from(1)) {
            // Note: s(1) = 1; any packing of >= 1 unit square needs L >= 1.
            // Still allow L > 0 mathematically, just require L > 0 strictly.
        }
        let threshold = BigRational::new(
            BigInt::from(self.threshold_num),
            BigInt::from(self.threshold_den),
        );

        let mut weighted_len_sum = BigInt::zero();
        let mut nonzero_shift_segments = 0usize;

        for (idx, seg) in self.segments.iter().enumerate() {
            if seg.a_num >= seg.b_num {
                return Err(format!(
                    "segment {} has invalid interval [{}, {}] (require a < b)",
                    idx, seg.a_num, seg.b_num
                ));
            }
            if !seg.is_zero_shift() {
                nonzero_shift_segments += 1;
            }
            let len_num = BigInt::from(seg.b_num as i128 - seg.a_num as i128);
            let w_num = BigInt::from(seg.weight_num);
            weighted_len_sum += w_num * len_num;
        }

        let total_num = BigInt::from(8u32) * weighted_len_sum;
        let total_den = BigInt::from(self.weight_denom) * BigInt::from(self.coord_denom);
        let total_mass = BigRational::new(total_num, total_den);
        let target_mass = BigRational::from_integer(BigInt::from(self.n)) * &threshold;
        let margin = &target_mass - &total_mass;

        if !margin.is_positive() {
            return Err(format!(
                "mass bound failed: total_mass = {} >= n * threshold = {} (margin = {})",
                total_mass, target_mass, margin
            ));
        }

        Ok(MassCheckReport {
            n: self.n,
            side_length,
            threshold,
            total_mass,
            target_mass,
            margin,
            segment_count: self.segments.len(),
            nonzero_shift_segments,
        })
    }
}
