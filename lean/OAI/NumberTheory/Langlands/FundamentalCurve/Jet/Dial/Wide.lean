module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-!
# Paying for excess intersection after a window image
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {s : Set Nat.Primes} {A : R.Bundle}

lemma wide [Excess R] (v : P.ValidOn s) {X Y : A.Cut} (x : A.Rational X) (y : A.Visible Y)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, ∀ p ∈ s, ∀ a b, C ≤ width a b →
      (P.spec p).excess a b A X Y ≤ width a b * ε := by
  obtain ⟨Z,z,sm⟩ := Metric.mem_closure_iff.mp y _ (half_pos pos)
  change A.Rational Z at z
  let F := (A.d (X ⊔ Z)).toReal + (A.d (X ⊓ Z)).toReal - (A.d X).toReal - (A.d Z).toReal
  refine ⟨F / (ε/2), ?_⟩
  intro p hp a b ab
  have := v.spec hp
  have h : (P.spec p).excess a b A X Z ≤ F := by
    simpa only [Finset.sum_singleton,v.weight hp,one_mul] using
      sum_weight_mul_excess_le (v := fun _ : Unit => P.place p)
        (fun _ _ k => (k (Subsingleton.elim ..)).elim)
        (fun _ => P.spec p) {()} (fun _ => a) (fun _ => b) x z
  refine ((P.spec p).excess_le a b A X X Y Z).trans ?_
  rw [dist_self,zero_add]
  refine (add_le_add (h.trans ((div_le_iff₀ (half_pos pos)).mp ab))
    (mul_le_mul_of_nonneg_left sm.le (le_max_right ..))).trans_eq ?_
  rw [width, ← mul_add,add_halves]

variable {p : Nat.Primes} {a b : ℝ} {W : R.C} [IsTorsion W]
local notation "sp" => P.sp p a b A

lemma billed (v : P.ValidOn s) (hp : p ∈ s)
    (k : Mor (P.reduce p a b A.obj) W) (X Y : A.Cut) :
    gap ⊤ (k.push (sp X) ⊔ k.push (sp Y)) ≤
      gap ⊤ (k.push (sp (X ⊔ Y))) + (P.spec p).excess a b A X Y := by
  rw [← k.push_sup]
  refine (gap_triangle _ _ _).trans (add_le_add le_rfl ((torsion_gap_push k _ _).trans ?_))
  have := v.spec hp
  rw [gap_eq, sup_eq_left.mpr (sup_le (v.sp_mono hp _ _ _ le_sup_left)
    (v.sp_mono hp _ _ _ le_sup_right)),v.rk_sp hp,
    Specialization.excess_eq, Place.len, v.weight hp, div_one]
  exact le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
