module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Scope
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API

/-!
# Low-high Frobenius constraint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real
open GField Incidence Restr

variable {K : GField} {b : Base} {t : ℕ} {H M : ℝ} {v : FinPlace K}
variable {s : FieldAt b} {P : Plan s}

namespace Scope

variable (p : Scope v P t H M)

lemma saturates (e : Entry b t) : Sparse.Saturated p.le (p.z.mesh e) := by
  intro g g' eq
  rw [p.z.mem, p.z.mem, ← res_res s.le p.le, ← res_res s.le p.le, eq]

lemma groups (h : P.High) :
    Sparse.Groups p.le (p.z.mesh (p.entry h)) (p.tag h) :=
  fun _ _ _ he => Subtype.ext he

lemma edge {bad : Finset Nat.Primes} (incl : b.excl ⊆ bad)
    (l : P.Low) (h : P.High) (x : P.L l) (i)
    (e : Sparse.Link bad ∅ p.le (p.z.mesh (p.entry h)) x.1 i) :
    P.Edge l h x (p.tag h i) := by
  obtain ⟨w, hb, -, lo, hi, hw⟩ := e
  change -(-(P.j h * L b)) ≤ logPrime w.p at lo
  change _ ≤ -(-(P.j h * L b) - span b) + 1 / 16 at hi
  rw [neg_neg] at lo
  have prime : exp (logPrime w.p) = w.p.val := exp_log (by exact_mod_cast w.p.property.pos)
  have base (n : ℕ) : exp (n * L b) = (b.p.val : ℝ)^n := by
    rw [L, exp_nat_mul, exp_log (by exact_mod_cast b.p.property.pos)]
  refine ⟨w, fun hw => hb (incl hw), ?_, ?_, hw⟩
  · have a := exp_le_exp.mpr lo
    rw [base, prime] at a
    exact_mod_cast a
  · have e : logPrime w.p ≤ log 2 + span b + P.j h * L b := by
      linarith only [hi, Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have a := exp_le_exp.mpr e
    rw [prime, exp_add, base, exp_add, span, base, exp_log (by norm_num)] at a
    unfold Base.factor
    exact_mod_cast a

end Scope
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
