module

public import OAI.NumberTheory.Langlands.OC.MatrixLaws
import OAI.NumberTheory.Langlands.OC.PrimeBudget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.OC.RealizationBasic

/-!
Prime calibration through width
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Realization

variable {s : Scale} {B : Base} [PathAPI] (r : Realization s B) (p : Nat.Primes)

theorem spRat_prime_width {a b h : ℝ} (hh : 0 < h) (hw : b - a ≤ h) :
    (B.prime p).spRat a b (B.R.unit.bip B.R.unit) (r.map .one .one (primeScalar s p h)).graph =
    (B.prime p).spRat a b (B.R.unit.bip B.R.unit) (Mor.graph 0) := by
  obtain ⟨_,hb,eq⟩ := prime_budget s p h hh
  exact r.calibration (.finite (botPrime p)) .one .one hb (by rwa [eq, neg_le, neg_sub])

theorem sp_prime_width [WireAPI] (z : Arith.Specialization (B.prime p)) [z.Good]
    {a b h : ℝ} (hh : 0 < h) (hw : b - a ≤ h) :
    z.sp a b (B.R.unit.bip B.R.unit) (r.map .one .one (primeScalar s p h)).graph =
    z.sp a b (B.R.unit.bip B.R.unit) (Mor.graph 0) := by
  let g := r.good ⊥
  rw [z.sp_eq_spRat _ _ (g.graph_rational (A:=.one) (C:=.one) (r.prime p h hh).1),
    z.sp_eq_spRat, r.spRat_prime_width p hh hw]
  rw [← g.zero (A:=.one) (B:=.one) rfl]
  exact g.graph_rational (A:=.one) (C:=.one) (Mat.budget_zero rfl 0).admissible

end Realization
end OAI.NumberTheory.Langlands.OC
