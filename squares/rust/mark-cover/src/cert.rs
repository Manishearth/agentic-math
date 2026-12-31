use serde::{Deserialize, Serialize};

/// Complete self-contained 3-part mark-cover certificate proving s(n) >= 2 * half_board / unit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Certificate {
    pub version: u32,
    pub n: usize,
    pub unit: i64,
    pub half_board: i64,
    pub own_radius: i64,
    pub marks: Vec<[i64; 2]>,
    pub angle_bins: AngleBinSpec,
    pub part1: Part1Cert,
    pub part2: Part2Cert,
    pub part3: Part3Cert,
}

/// Rational Weierstrass angle discretization t_k = grid[k] / q on [0, 1].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AngleBinSpec {
    pub k: usize,
    pub q: i64,
    pub grid: Vec<i64>,
}

/// Part 1: exact rational strip-sweep covering proof over t in [0, 1].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Part1Cert {
    pub qt: i64,
    pub intervals: Vec<CoverInterval>,
}

/// A single rational angle interval [t0_num / qt, t1_num / qt] and its u-strips.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoverInterval {
    pub t0_num: i64,
    pub t1_num: i64,
    pub slices: Vec<CoverSlice>,
}

/// A single strip u in [u_lo, u_hi] (integer ticks) covered by an ordered chain of marks.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoverSlice {
    pub u_lo: i64,
    pub u_hi: i64,
    pub marks: Vec<usize>,
}

/// Part 2: exact D4 symmetry group and orbit reduction metadata.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Part2Cert {
    pub symmetries: Vec<SymmetryElem>,
    pub num_subsets: usize,
    pub num_orbits: usize,
}

/// One element of D4 preserving the mark set.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymmetryElem {
    pub name: String,
    /// D4 element index in 0..8 matching `marks::apply_d4`.
    pub d4_id: u8,
    /// Permutation: mark `i` maps to mark `perm[i]`.
    pub perm: Vec<usize>,
}

/// Part 3: collection of UNSAT cores and their exact branch-and-bound proof trees.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Part3Cert {
    pub cores: Vec<CoreCert>,
}

/// One UNSAT core (subset of occupied marks) and its refutation tree.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoreCert {
    pub id: usize,
    /// Sorted global mark indices belonging to this core.
    pub marks: Vec<usize>,
    pub tree: ProofNode,
}

/// Branch-and-bound proof tree node.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "t")]
pub enum ProofNode {
    #[serde(rename = "B")]
    Branch {
        /// Local square index in `core.marks` (0..core.marks.len()).
        sq: usize,
        /// 0: bin split (b < thresh vs b >= thresh),
        /// 1: rel x split (dx <= thresh vs dx >= thresh),
        /// 2: rel y split (dy <= thresh vs dy >= thresh),
        /// 3: rel (x+y) split (dx+dy <= thresh vs dx+dy >= thresh),
        /// 4: rel (x-y) split (dx-dy <= thresh vs dx-dy >= thresh).
        kind: u8,
        thresh: i64,
        left: Box<ProofNode>,
        right: Box<ProofNode>,
    },
    #[serde(rename = "L")]
    Leaf { reason: LeafReason },
}

/// Exact refutation reason at a leaf after propagation.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "r")]
pub enum LeafReason {
    /// Local square `sq` has empty live-bin domain.
    #[serde(rename = "E")]
    EmptyDomain { sq: usize },
    /// Horizontal line y = c has guaranteed chord sum > 2 * half_board.
    #[serde(rename = "H")]
    LineCutH { c: i64 },
    /// Vertical line x = c has guaranteed chord sum > 2 * half_board.
    #[serde(rename = "V")]
    LineCutV { c: i64 },
}

impl ProofNode {
    pub fn count_leaves(&self) -> usize {
        match self {
            ProofNode::Leaf { .. } => 1,
            ProofNode::Branch { left, right, .. } => left.count_leaves() + right.count_leaves(),
        }
    }

    pub fn max_depth(&self) -> usize {
        match self {
            ProofNode::Leaf { .. } => 0,
            ProofNode::Branch { left, right, .. } => 1 + left.max_depth().max(right.max_depth()),
        }
    }
}
