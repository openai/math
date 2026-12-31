module

public import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.Length.WindowRank

/-!
# Ratios through growing widths

Used in the pressure saturation conclusion. For a constant-height
array of recession offers, joint length per unit height increases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac

universe u

section
variable {C : Ac} [Abel C] [TauDepth C] [Measured C]
  {X : C}

/-- Relation through two windows. -/
theorem rk_tau_div_mono (S : Sb X) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h : (tau b X).push S = ⊥) :
    rk ((tau (b - a) X).push S) / a ≤ rk S / b := by
  let := (len C).balanced_of_tau
  have z (d : ℝ) : (len C).h S.obj d =
      rk S - rk ((tau d X).push S) := by
    have := (len C).rk_seq_tau S.incl d
    simp only [Length.rk, Mor.range_seq, Sb.range_incl] at this
    rw [Sb.rk_eq, Sb.rk_eq, this, sub_sub_cancel]
  have := (len C).sec_anti_left S.obj le_rfl (sub_nonneg.mpr hab)
    (sub_lt_self b ha)
  simpa only [Length.sec, tau_zero, Mor.aid_push, z, h, Sb.rk_bot,
    sub_zero, sub_sub_cancel] using this
end

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {A : FB C} {ι : Type*}

theorem rk_sup_genTail_eq (t : Finset ι) (S : ι → Sb (gen C A)) {d a : ℝ} (h : a ≤ d) :
    rk (t.sup fun i => genTail d a (S i)) = rk (t.sup fun i => genRed a (S i)) := by
  have p : _ = t.sup (fun i => genTail d a (S i)) :=
    eq_of_forall_ge_iff (a := (up A h).push (t.sup fun i => genRed a (S i))) fun y => by
      simp only [Mor.push_le_iff, Finset.sup_le_iff, genTail_of_le h]
  rw [← p]
  exact (len C).sb_push_monic (monic_up A h) _

theorem rk_sup_genRed_div_mono (t : Finset ι) (S : ι → Sb (gen C A))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rk (t.sup fun i => genRed a (S i)) / a ≤
    rk (t.sup fun i => genRed b (S i)) / b := by
  let B := t.sup fun i => genRed b (S i)
  have p (d : ℝ) :
      t.sup (fun i => genTail b d (S i)) = (tau (b-d) _).push B :=
    eq_of_forall_ge_iff fun y => by
      simp only [genTail, Mor.push_le_iff, B, Finset.sup_le_iff]
  rw [← rk_sup_genTail_eq _ _ hab, p]
  refine rk_tau_div_mono B ha hab ?_
  simpa [genTail_nonpos _ (le_refl (0:ℝ))] using (p 0).symm

theorem rk_sup_genTail_div_mono (t : Finset ι) (S : ι → Sb (gen C A)) {a b d e : ℝ}
    (ha : 0 < a) (had : a ≤ d) (hbe : b ≤ e) (hab : a ≤ b) :
    rk (t.sup fun i => genTail d a (S i)) / a ≤
    rk (t.sup fun i => genTail e b (S i)) / b := by
  rw [rk_sup_genTail_eq _ _ had, rk_sup_genTail_eq _ _ hbe]
  exact rk_sup_genRed_div_mono t S ha hab

end OAI.NumberTheory.Langlands.LatticeModifications
