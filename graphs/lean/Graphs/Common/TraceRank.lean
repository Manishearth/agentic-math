import Graphs.Common.TraceRank.PermMatrix
import Graphs.Common.TraceRank.Rational
import Graphs.Common.TraceRank.PIDModule
import Graphs.Common.TraceRank.PIDRank
import Graphs.Common.TraceRank.Identity

/-!
# Elementary PID Trace–Rank Identity over `Localization.Away N`

Umbrella module re-exporting the self-contained, elementary PID proof of the Trace–Rank Identity
for idempotent matrices over `Localization.Away (N : ℤ)` commuting with a permutation matrix of
prime order `p` not dividing `N`:

* `Graphs.Common.TraceRank.PermMatrix`: permutation matrices `permMatrix` and canonical
  `Localization.Away N` homomorphisms (`awayToRat`, `awayToZMod`).
* `Graphs.Common.TraceRank.Rational`: rational prime-order trace integrality
  (`trace_perm_mul_idempotent_int`) and Galois invariance (`trace_perm_pow_mul_idempotent_eq`).
* `Graphs.Common.TraceRank.PIDModule`: `p`-torsion `ZMod p`-module structures, cyclotomic
  polynomial decomposition, and permutation-orbit cohomology helpers.
* `Graphs.Common.TraceRank.PIDRank`: telescoping PID cyclic rank relation and rational span
  rank preservation.
* `Graphs.Common.TraceRank.Identity`: the Trace–Rank Identity
  (`trace_perm_mul_idempotent_eq_finrank`), `p = 2` specialization, and
  `finrank_idempotent_zmod_eq_val_trace`.
-/
