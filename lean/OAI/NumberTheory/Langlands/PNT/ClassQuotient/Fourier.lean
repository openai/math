module
public import OAI.NumberTheory.Langlands.HeckePNT
import OAI.NumberTheory.Langlands.PNT.Operations
import Mathlib.GroupTheory.FiniteAbelian.Duality

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
/-!
# Prime laws on a finite quotient

Character expansion of a point mass in a finite abelian quotient of
the idele class group. Including ramification (characters zero there),
the values are nonnegative; at a place where the projection is unramified
this is ordinary orthogonality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.PNT
open Classical Finset _root_.Filter

/-- Surjective continuous projection, written without topology on the discrete target. -/
structure ClassQuotient (F G : Type) [Field F] [NumberField F] [CommGroup G] where
  pr : IdeleClass F →* G
  lc : IsLocallyConstant pr
  surj : Function.Surjective pr

namespace ClassQuotient

open Langlands

variable {F G : Type} [Field F] [NumberField F] [CommGroup G]
  (P : ClassQuotient F G) (v : FinPlace F) (χ ψ : G →* ℂˣ) (g : G)

def char : HeckeChar F :=
  ⟨χ.comp P.pr, (P.lc.comp _).continuous⟩

@[simp] theorem char_apply (x) : P.char χ x = χ (P.pr x) := rfl

@[simp] theorem char_eq_one : P.char χ = 1 ↔ χ = 1 := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  ext g
  obtain ⟨x,rfl⟩ := P.surj g
  rw [← char_apply, h]
  rfl

def image : G :=
  P.pr (IdeleClass.single v.toPlace (uniformizer v.Comp))

def Unram : Prop :=
  ∀ x : v.Compˣ, ‖(x : v.Comp)‖ = 1 → P.pr (IdeleClass.single v.toPlace x) = 1

theorem atPrime :
    (P.char χ).atPrime v =
      if ((P.char χ).localComponent v.toPlace).Unramified then (χ (P.image v) : ℂ) else 0 := by
  unfold HeckeChar.atPrime LocalChar.roots
  split
  · rw [Multiset.sum_singleton]; rfl
  · exact Multiset.sum_zero

theorem unramified (h : P.Unram v) :
    ((P.char χ).localComponent v.toPlace).Unramified := by
  intro x hx
  rw [HeckeChar.localComponent_apply, char_apply, h x hx, map_one]

variable [Finite G]

theorem norm_eval : ‖(χ g : ℂ)‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.card_pos (α := G)).ne', ← norm_pow,
    ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one, norm_one, one_pow]

theorem unitary : (P.char χ).IsUnitary := fun _ => norm_eval χ _

@[no_expose] def characters (G : Type) [CommGroup G] [Finite G] : Finset (G →* ℂˣ) :=
  Set.finite_univ.toFinset

@[simp] theorem mem_characters : χ ∈ characters G := by simp [characters]

@[simp] theorem card_characters : (characters G).card = Nat.card G := by
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
  let := Fintype.ofFinite (G →* ℂˣ)
  simp [characters, Nat.card_eq_fintype_card]

theorem finiteOrder : IsOfFinOrder (P.char χ) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card G, Nat.card_pos, ?_⟩
  refine ContinuousMonoidHom.ext fun x => ?_
  rw [ContinuousMonoidHom.pow_apply, char_apply, ← map_pow, pow_card_eq_one', map_one]
  rfl

/-- Weighted kernel. -/
def sample (g : G) (v : FinPlace F) : ℝ :=
  (∑ χ ∈ characters G, (χ g⁻¹ : ℂ) * (P.char χ).atPrime v).re

theorem sample_le : P.sample g v ≤ Nat.card G := by
  unfold sample
  rw [Complex.re_sum]
  refine (sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
  intro χ _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_eval, one_mul]
  exact HeckeChar.atPrime_norm_le (P.unitary χ) v

private theorem sample_zero
    (h : ((P.char χ).localComponent v.toPlace).Unramified)
    (hne : χ (g⁻¹ * P.image v) ≠ 1) : P.sample g v = 0 := by
  let f (ψ : G →* ℂˣ) : ℂ := (ψ g⁻¹ : ℂ) * (P.char ψ).atPrime v
  have he (ψ : G →* ℂˣ) : f (χ*ψ) = χ (g⁻¹ * P.image v) * f ψ := by
    have hm : P.char (χ*ψ) = P.char χ * P.char ψ := rfl
    unfold f
    rw [P.atPrime, P.atPrime]
    simp only [hm, HeckeChar.localComponent_mul, LocalChar.unramified_mul_iff_right h,
      MonoidHom.mul_apply, map_mul, Units.val_mul]
    split <;> ring
  have hz : (χ (g⁻¹ * P.image v) : ℂ) * ∑ ψ ∈ characters G, f ψ =
      1 * ∑ ψ ∈ characters G, f ψ := by
    rw [one_mul, mul_sum]
    refine sum_equiv (Equiv.mulLeft χ) (by simp) ?_
    intro ψ _
    exact (he ψ).symm
  have z := (mul_eq_mul_right_iff.mp hz).resolve_left (fun e => hne (Units.ext e))
  change (∑ ψ ∈ characters G, f ψ).re = _
  rw [z, Complex.zero_re]

theorem sample_nonneg : 0 ≤ P.sample g v := by
  by_cases hx : ∃ χ : G →* ℂˣ, ((P.char χ).localComponent v.toPlace).Unramified ∧
    χ (g⁻¹ * P.image v) ≠ 1
  · obtain ⟨χ,h,ne⟩ := hx
    rw [P.sample_zero v χ g h ne]
  · rw [sample, Complex.re_sum]
    refine sum_nonneg fun χ _ => ?_
    rw [P.atPrime]
    split
    · next h =>
        have : χ (g⁻¹ * P.image v) = 1 := by
          by_contra ne
          exact hx ⟨χ,h,ne⟩
        rw [← Units.val_mul, ← map_mul, this]
        exact zero_le_one
    · simp

theorem sample_eq (h : P.Unram v) :
    P.sample g v = if P.image v = g then (Nat.card G : ℝ) else 0 := by
  split
  · next he =>
      unfold sample
      simp [P.atPrime, P.unramified v _ h, he]
  · next he =>
      obtain ⟨χ,hne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ
        (show g⁻¹ * P.image v ≠ 1 by simpa [inv_mul_eq_one] using Ne.symm he)
      exact P.sample_zero v χ g (P.unramified v χ h) hne

theorem error_sample (X : ℝ) :
    ‖(ideals F).theta (P.sample g) X - X‖ ≤ ∑ χ ∈ characters G,
      ‖(ideals F).theta (P.char χ).atPrime X - X • (if P.char χ = 1 then (1:ℂ) else 0)‖ := by
  let d (χ : G →* ℂˣ) := if P.char χ = 1 then (1:ℂ) else 0
  have he : (ideals F).theta (P.sample g) X - X =
      (∑ χ ∈ characters G, (χ g⁻¹ : ℂ) *
        ((ideals F).theta (P.char χ).atPrime X - X • d χ)).re := by
    simp only [mul_sub, sum_sub_distrib, Complex.sub_re]
    congr 1
    · unfold Size.theta sample
      conv_rhs => arg 1; simp only [mul_sum, mul_smul_comm]; rw [sum_comm]
      simp only [← smul_sum, Complex.re_sum, Complex.smul_re]
    · simp [d, smul_ite, mul_ite]
  rw [he]
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  refine norm_sum_le_of_le _ fun χ _ => ?_
  rw [norm_mul, norm_eval, one_mul]

theorem sample_law (r : Rate)
    (h : ∀ χ : G →* ℂˣ, HasPrimeLaw r (ideals F) (P.char χ).atPrime
      (if P.char χ = 1 then 1 else 0)) :
    HasPrimeLaw r (ideals F) (P.sample g) 1 := by
  have hr (s : Finset (G →* ℂˣ)) : r.Controls (fun X => ∑ χ ∈ s,
      ‖(ideals F).theta (P.char χ).atPrime X - X • (if P.char χ = 1 then (1:ℂ) else 0)‖) := by
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using Rate.Controls.zero r
    | @insert χ s hn ih =>
      simpa only [sum_insert hn] using (h χ).controls.add ih
  refine (hr (characters G)).mono fun X _ => ?_
  rw [smul_eq_mul, mul_one]
  exact P.error_sample g X

end OAI.NumberTheory.Langlands.PNT.ClassQuotient
