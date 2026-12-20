module
public import OAI.NumberTheory.ShaAV.Seed.SpanConfig
public import OAI.NumberTheory.ShaAV.Seed.Index.Interface
public import OAI.NumberTheory.ShaAV.Torus.API

/-!
# Killing the base locus by the index bound

Suppose we can move a section by any conjugation fixing the difference
of the two marks, translating by the twist to stay aligned with the tubes.
If all these moves lie (up to multiplication by basepoint-free factors)
in a common linear system of moderate degree, this system must be
basepoint-free: a leftover base point would give a forbidden invariant cut.
The hardness threshold to exclude this is polynomial in the degree of the
system and in the torsion order of the mark difference.

Compare the move argument on elliptic curves in `ShaFiniteness.Seed.Move`;
here the invariant locus may a priori have positive dimension.
-/

@[expose] public section
noncomputable section

namespace SAV.Span.Config

open OAI.NumberTheory.ShaFiniteness Module

variable {X : AV} {F : Amb} {hF : X.Defined F} (c : Config hF)

private lemma back_comp (g h : fixer F) (x : X) :
    c.back h (c.T.act g (c.u + x) - c.u) = c.back (g⁻¹ * h) x := by
  rw [back, back, add_sub_cancel, mul_inv_rev, inv_inv, c.T.act_mul]

variable [NumberField F] [TorusKit]

private lemma field_τ :
    ∃ E : Amb, NumberField E ∧
      finrank ℚ E ≤ c.D^(2*X.g) * finrank ℚ F ∧
      (X.auto hF).Defined E c.τ := by
  have sm := ((X.auto_defined_of_le hF c.le).mpr c.τRat).smooth
  refine ⟨_, sm.numberField_field F, ?_, sm.defined_field F⟩
  rw [sm.finrank_field le_rfl, ← X.torsion_card c.D c.Dpos]
  apply Nat.mul_le_mul_right
  have : NeZero c.D := ⟨c.Dpos.ne'⟩
  change _ ≤ Nat.card ↥(X.torsion c.D : Set X)
  rw [Nat.card_coe_set_eq]
  have : Finite ↥(X.torsion c.D : Set X) := X.torsion_finite _
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨g,_,rfl⟩
  change c.D • (X.auto hF).act g c.τ = 0
  rw [← GAction.act_nsmul, c.torsion, GAction.act_zero]

/-- No leftover basepoint in a system that permits moving the section `f`. -/
theorem base_free [IndexTheory] [X.Simple] (hF : X.Defined F) :
    ∃ C₀ : ℕ, ∀ (c : Config hF) {C : ℕ}, C₀ ≤ C → c.T.Hard (c.threshold C) →
      ∀ {d : ℕ} {f : X → ℂ} {W : Submodule ℂ (X → ℂ)},
      d ≤ c.L → f ≠ 0 → W ≤ X.forms d →
      (∀ g : fixer F, X.act g.val c.τ = c.τ →
        ∀ x, f (c.back g x) ≠ 0 →
          ∃ b ∈ W, b x ≠ 0 ∧ ∀ y, f (c.back g y) = 0 → b y = 0) →
      ∀ x, ∃ b ∈ W, b x ≠ 0 := by
  obtain ⟨I, ind⟩ := IndexTheory.index X
  let R := finrank ℚ F
  refine ⟨2*X.g + R + I, ?_⟩
  intro c C hC hard d f W hd hf hW move
  obtain ⟨E, _, hE, hτ⟩ := c.field_τ
  have high : c.T.Hard ((finrank ℚ E : ℝ) * ((d : ℝ) + 2)^I) := by
    intro x s hs
    apply le_trans _ (hard x s hs)
    unfold threshold
    norm_cast
    let b := c.L * c.D + 2
    apply le_trans _ (Nat.pow_le_pow_right (by omega) hC)
    rw [pow_add, pow_add]
    have hD : c.D ≤ b :=
      (Nat.le_mul_of_pos_left _ c.Lpos).trans (Nat.le_add_right _ _)
    have hR : R ≤ b^R :=
      (Nat.lt_two_pow_self (n := R)).le.trans (Nat.pow_le_pow_left (by unfold b; omega) _)
    have hd' : d+2 ≤ b :=
      Nat.add_le_add_right (hd.trans (Nat.le_mul_of_pos_right _ c.Dpos)) _
    exact Nat.mul_le_mul (hE.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hD _) hR))
      (Nat.pow_le_pow_left hd' _)
  let S := {x | ∀ g : fixer F, Fixes g.val E → f (c.back g x) = 0}
  have sep : ∀ x ∉ S, ∃ b ∈ W, b x ≠ 0 ∧ ∀ y ∈ S, b y = 0 := by
    intro x hx
    change ¬ ∀ _, _ at hx
    push Not at hx
    obtain ⟨g,hg,hx⟩ := hx
    obtain ⟨b,hb,ne,h⟩ := move g (hτ g hg) x hx
    exact ⟨b,hb,ne,fun y hy => h y (hy g hg)⟩
  intro x
  by_cases hx : x ∈ S
  · refine False.elim (ind hF c.T d S c.u ⟨x,hx⟩ ?_ ?_ ?_ high)
    · intro hall
      apply hf
      funext y
      have hy : y ∈ S := hall.symm ▸ Set.mem_univ _
      simpa [back] using hy 1 (fun _ _ => rfl)
    · intro y hy
      obtain ⟨b,hb,ne,h⟩ := sep y hy
      exact ⟨b,hW hb,h,ne⟩
    · intro g hg y hy t ht
      rw [back_comp]
      exact hy _ (hg.inv.mul ht)
  · obtain ⟨b,hb,ne,_⟩ := sep x hx
    exact ⟨b,hb,ne⟩

end SAV.Span.Config
