module

public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Detecting triviality on finite-index subgroups
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

variable {k G H : Type} [Field k] [CharZero k] [Group G] [Group H]

/-- If a cocycle restricts to a coboundary on a subgroup of finite index, it is a coboundary.
No continuity hypotheses. -/
theorem coboundary_of_restrict
    {M : Type*} [AddCommGroup M] [Module k M] (ρ : Representation k G M)
    (c : G → M) (hc : ∀ g h, c (g*h) = c g + ρ g (c h))
    (i : H →* G) [i.range.FiniteIndex]
    (x : M) (hx : ∀ h, c (i h) = ρ (i h) x - x) :
    ∃ y, ∀ g, c g = ρ g y - y := by
  let T (g : G) := ρ g x - c g
  have hT (a b : G) : T (a*b) = ρ a (T b) - c a := by
    unfold T; rw [hc, map_mul, Module.End.mul_apply, map_sub]; abel
  let S : G ⧸ i.range → M := Quotient.lift T (by
    intro a b hab
    obtain ⟨h,e⟩ := QuotientGroup.eq.mp (Quotient.sound hab)
    have : b = a * i h := by rw [e]; group
    rw [this, hT]
    simp [T, hx])
  have hS (g : G) (r : G ⧸ i.range) : ρ g (S r) = S (g • r) + c g := by
    induction r using Quotient.inductionOn with
    | _ a =>
      change ρ g (T a) = T (g*a) + c g
      rw [hT, sub_add_cancel]

  let := Fintype.ofFinite (G ⧸ i.range)
  let n : k := Fintype.card (G ⧸ i.range)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨n⁻¹ • ∑ r, S r, fun g => ?_⟩
  have perm : (∑ r, S (g • r)) = ∑ r, S r :=
    Equiv.sum_comp (MulAction.toPerm g) S
  rw [map_smul, map_sum]
  simp_rw [hS]
  rw [Finset.sum_add_distrib, perm, smul_add, add_sub_cancel_left]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  exact (inv_smul_smul₀ hn _).symm

namespace FRep

variable [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G]
  [TopologicalSpace H]

lemma injective_resH1 (X : FRep k G) (i : H →* G) (hi : Continuous i) [i.range.FiniteIndex] :
    Function.Injective (X.resH1 i hi) := by
  rw [injective_iff_map_eq_zero]
  intro c
  induction c using H1.inductionOn with
  | mk z =>
    rw [resH1_mkH1, mkH1_eq_zero, mkH1_eq_zero]
    rintro ⟨x,hx⟩
    exact coboundary_of_restrict X.ρ z z.map_mul i x hx

end FRep
end OAI.NumberTheory.Langlands
