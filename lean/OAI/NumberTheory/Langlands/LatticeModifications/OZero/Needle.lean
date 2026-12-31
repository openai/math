module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
import OAI.CategoryTheory.Langlands.FBWin

/-!
# Needle estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open CategoryTheory.Langlands

open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

section
variable {A : FB C} {Ω h : ℝ}

lemma tail_eq (hh : h ≤ Ω) (x : Sb (gen C A)) :
    genTail Ω h x = genRed Ω x ⊓ Depths.K h _ := by
  rw [genTail_of_le hh, ← genRed_up x hh, Mor.push_pull,
    (exact_up_tau A hh).range, tau_ker]

lemma tail_gap (hh : h ≤ Ω) (x y : Sb (gen C A)) :
    gap (genTail Ω h x) (genRed Ω y) ≤ gap x y * max h 0 := by
  have h₁ : genTail Ω h (x ⊓ y) ≤ genTail Ω h x := genTail_mono _ _ inf_le_left
  have h₂ : genTail Ω h (x ⊓ y) ≤ genRed Ω y :=
    (genTail_mono Ω h (inf_le_right (b := y))).trans (by rw [tail_eq hh]; exact inf_le_left)
  refine (sub_le_sub_left (rk_mono (le_inf h₁ h₂)) (rk _)).trans_eq ?_
  rw [rk_genTail_of_le hh, rk_genTail_of_le hh, ← mul_sub, mul_comm]
  rfl
end

lemma needle_eq (t : Terrain l y) (w : Sigils) {Z} (P : t.venue.Pose Z)
    {Ω h : ℝ} (hh : h ≤ Ω) :
    needle D t w P Ω h = genTail Ω h (D.rect t w P) :=
  (tail_eq hh _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
