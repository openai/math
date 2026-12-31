module

public import OAI.NumberTheory.Langlands.Harmonic.KernelUnary
public import OAI.NumberTheory.Langlands.FlowGalois

/-!
# Flow and field descent: restriction and transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions.Kernel HilbRep

variable {K : Type} [Group K] [TopologicalSpace K]
    (H : Harmonic K) {A B : OpenSubgroup K} (h : B ≤ A) (E : HilbRep (TimeGroup A))
    [FiniteDimensional ℂ E] (d : Fin 3)

theorem restrict_flowIn (x) :
    H.flowIn (E.fieldRes h) d (H.restrictFlow d h E x) = H.flowIn E d x := rfl

variable [IsTopologicalGroup K] [CompactSpace K]
variable (j : A ⧸ relGroup h → A)

attribute [local instance] HilbRep.relFintype

/-- Transfer sum on representatives (left cosets; inverse translates). -/
def shiftSum : H.RE E 1 →L[ℂ] H.RE E 1 :=
  ∑ g, H.shiftE E (1, j g)⁻¹

theorem transfer_flowIn (hj : ∀ g, ↑(j g) = g) (x) :
    H.flowIn E d (H.transferFlow d h E x) =
      H.shiftSum h E j (H.flowIn (E.fieldRes h) d x) := by
  let V := H.coeff d A E
  change H.feedIn E d (V.transfer h x).val =
    H.shiftSum h E j (H.feedIn E d x.val)
  erw [transfer_apply, map_sum, shiftSum, sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [shiftE_feedIn, inv_inv]
  congr 1
  exact (congrArg (V.coset h x) (hj g)).symm.trans (V.coset_eq h x (j g))

/-- Projection formula with a fixed class as first input. -/
theorem projection_flowIn
    (F G : HilbRep (TimeGroup A)) (m : E →L[ℂ] F →L[ℂ] G)
    (hm : ∀ k x y, G.ρ (1, k) (m x y) = m (E.ρ (1, k) x) (F.ρ (1, k) y))
    (x) (y) :
    H.shiftSum h G j (H.prodRE 1 m (H.flowIn E d x) y) =
      H.prodRE 1 m (H.flowIn E d x) (H.shiftSum h F j y) := by
  simp only [shiftSum, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hx : H.shiftE E (1, j g)⁻¹ (H.flowIn E d x) = H.flowIn E d x := by
    rw [shiftE_flowIn, Prod.fst_inv, inv_one, map_one]; rfl
  conv_rhs => rw [← hx]
  apply (H.R 1).prodTwist_natural
  rw [inv_inv]; exact hm _

omit [IsTopologicalGroup K] [CompactSpace K] in
/-- Integration after restriction (literal inclusion), with field normalization. -/
theorem field_integral_index (x : H.RE ℂ 1) :
    H.topScalar B.index x = (relGroup h).index * H.topScalar A.index x := by
  have he : relGroup h = B.toSubgroup.subgroupOf A.toSubgroup := by
    ext z
    exact ⟨by rintro ⟨y,rfl⟩; exact y.prop, fun hz => ⟨⟨z,hz⟩, rfl⟩⟩
  have hi : (relGroup h).index * A.index = B.index := by
    rw [he]; exact Subgroup.relIndex_mul_index h
  rw [← hi, Nat.cast_mul, topScalar, mul_smul]
  rfl

end OAI.NumberTheory.Langlands.Harmonic
