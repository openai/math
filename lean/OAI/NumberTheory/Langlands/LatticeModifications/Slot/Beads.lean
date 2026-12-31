module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Dot

/-!
# Disjoint far slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]
variable {X : B.R.N} {L : T.Lock}

open Finset

def Spaced (r : ℕ → T.Z) : Prop :=
  ∀ i j, i ≠ j → 2 ≤ |(r i).1.toAdd - (r j).1.toAdd|

lemma bead_mass {y : J} {x : (L.prod J).pred X}
    {c : ℝ} (d : Dot y x c) {r} (hr : Spaced (T := T) r) (s : Finset ℕ) :
    (s.sup (fun i => d.f.right (r i))).mass = s.card * d.f.mass := by
  let f := fun i => d.f.right (r i)
  have dis (i j : ℕ) (hne : i ≠ j) (u) (h : f i u ≠ 0) : f j u = 0 := by
    by_contra h'
    have h₁ := d.local_time (u * (r i)⁻¹) h
    have h₂ := d.local_time (u * (r j)⁻¹) h'
    simp at h₁ h₂
    cases le_total 0 ((r i).1.toAdd - (r j).1.toAdd) with
    | inl hz =>
      linarith [hr i j hne, abs_of_nonneg hz, abs_lt.mp h₁, abs_lt.mp h₂]
    | inr hz =>
      linarith [hr i j hne, abs_of_nonpos hz, abs_lt.mp h₁, abs_lt.mp h₂]
  have off (i : ℕ) (u) (h : f i u ≠ 0) (t : Finset ℕ) (ht : i ∉ t) :
      (t.sup f).toFun u = 0 := by
    induction t using Finset.induction_on with
    | empty => rfl
    | insert j s _ ih =>
      simp only [mem_insert, not_or] at ht
      rw [sup_insert, Profile.sup_apply, dis i j ht.1 u h, ih ht.2, sup_idem]
  change (s.sup f).mass = _
  induction s using Finset.induction_on with
  | empty =>
    rw [sup_empty]
    change (0 : Profile T.K).mass = _
    simp
  | insert i s hi ih =>
    have eq : f i ⊓ s.sup f = 0 := by
      ext u
      rw [Profile.inf_apply, Profile.zero_apply]
      by_cases h : f i u = 0
      · rw [h]
        exact inf_eq_left.mpr (Profile.nonneg_apply ..)
      rw [off i u h _ hi]
      exact inf_eq_right.mpr (Profile.nonneg_apply ..)
    have add := Profile.mass_sup_add_mass_inf (f i) (s.sup f)
    have : (f i).mass = d.f.mass := d.f.mass_right _
    rw [eq, Profile.mass_zero, add_zero, this, ih] at add
    rw [sup_insert, add, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
