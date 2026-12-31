module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Roll
public import OAI.NumberTheory.Langlands.Harmonic.Ops
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Invariants
public import OAI.NumberTheory.Langlands.Perfect

/-!
# Unary classes with coefficients and flow

Paper 3 §26.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions.Kernel PTensor
open scoped _root_.TensorProduct

section

variable (E F : Type)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma lift_mkHilb_bijective :
    Function.Bijective (PTensor.lift (TensorProduct.mkHilb ℂ F E).flip) := by
  let e := (ofTensorLeft ℂ E F).symm.trans (TensorProduct.comm ℂ E F)
  have h : ⇑(PTensor.lift (TensorProduct.mkHilb ℂ F E).flip) = ⇑e := by
    funext t
    induction t using PTensor.leftInduction with
    | add _ _ h k => simp [h,k]
    | tmul a x => simp [e]
  rw [h]
  exact e.bijective

@[no_expose] def swapFinite : E ⊗π[ℂ] F ≃L[ℂ] F ⊗[ℂ] E :=
  .ofBijective _ (LinearMap.ker_eq_bot.mpr (lift_mkHilb_bijective E F).1)
    (LinearMap.range_eq_top.mpr (lift_mkHilb_bijective E F).2)

lemma swapFinite_tmul (a x) :
    swapFinite E F (a ⊗πₜ[ℂ] x) = x ⊗ₜ[ℂ] a :=
  PTensor.lift_tmul (TensorProduct.mkHilb ℂ F E).flip a x

end

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]


def feedIn (d : Fin 3) : (H.grade d) ⊗[ℂ] E →L[ℂ] H.RE E 1 :=
  (map (.id ℂ E) (H.gradeIn d)).comp (swapFinite E _).symm.toContinuousLinearMap

def feedOut (d : Fin 3) : H.RE E 1 →L[ℂ] (H.grade d) ⊗[ℂ] E :=
  (swapFinite E _).toContinuousLinearMap.comp (map (.id ℂ E) (H.gradeOut d))

lemma feedIn_tmul (d x a) :
    H.feedIn E d (x ⊗ₜ[ℂ] a) = a ⊗πₜ[ℂ] H.gradeIn d x := by
  rw [← swapFinite_tmul]
  simp [feedIn]

lemma feedOut_tmul (d a x) :
    H.feedOut E d (a ⊗πₜ[ℂ] x) = H.gradeOut d x ⊗ₜ[ℂ] a := by
  simp [feedOut, swapFinite_tmul]

lemma feedOut_in (d t) : H.feedOut E d (H.feedIn E d t) = t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h k => simp [h,k]
  | tmul x a => rw [feedIn_tmul, feedOut_tmul, H.gradeOut_in]

lemma feedIn_out (d : Fin 3) (x) :
    H.feedIn E d (H.feedOut E d x) = (H.grE E 1).proj d.val x := by
  induction x using PTensor.leftInduction with
  | add _ _ h k => simp [h,k]
  | tmul a x =>
    rw [feedOut_tmul, feedIn_tmul, H.gradeIn_out, grE, CGrade.proj_twist, map_tmul]
    rfl

abbrev legsE : Legs (H.RE E 1) where
  gr d := (H.grade d) ⊗[ℂ] E
  i := H.feedIn E
  p := H.feedOut E

lemma presents_legsE : (H.legsE E).Presents (H.grE E 1) where
  low := H.height_unary
  left := H.feedOut_in E
  right := H.feedIn_out E

lemma homog_feedIn (d : Fin 3) (t) : (H.grE E 1).Homog d.val (H.feedIn E d t) :=
  (H.presents_legsE E).homog d t

def feedEquiv (d : Fin 3) : (H.grade d) ⊗[ℂ] E ≃L[ℂ] (H.grE E 1).piece d.val :=
  .equivOfInverse' ((H.feedIn E d).codRestrict _ (H.homog_feedIn E d))
    ((H.feedOut E d).comp (Submodule.subtypeL _))
    (ContinuousLinearMap.ext fun x => Subtype.ext
      ((H.feedIn_out E d _).trans (((H.grE E 1).mem_piece).mp x.prop).proj_self))
    (ContinuousLinearMap.ext (H.feedOut_in E d))

lemma feedEquiv_val (d t) : (H.feedEquiv E d t).val = H.feedIn E d t := rfl

lemma pullR_shift (z x) : H.pullR (shift z) x = H.unaryPull z x := by
  rw [shift, pullR_one, Arena.leg_single]
  rfl


variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

lemma shift_feedIn (d z) (f : E →L[ℂ] F) (t) :
    H.pullRE (shift z) f (H.feedIn E d t) =
      H.feedIn F d (TensorProduct.mapL ((H.grade d).ρ z⁻¹) f t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h k => simp [h,k]
  | tmul =>
    rw [feedIn_tmul, pullRE, map_tmul, Arena.SHom.L_coe, pullR_shift, unaryPull_gradeIn,
        TensorProduct.mapL_tmul, feedIn_tmul]

lemma feedOut_shift (d z) (f : E →L[ℂ] F) (x) :
    H.feedOut F d (H.pullRE (shift z) f x) =
      TensorProduct.mapL ((H.grade d).ρ z⁻¹) f (H.feedOut E d x) := by
  induction x using PTensor.leftInduction with
  | add _ _ h k => simp [h,k]
  | tmul =>
    rw [H.feedOut_tmul E, pullRE, map_tmul, Arena.SHom.L_coe, pullR_shift, feedOut_tmul,
        gradeOut_unaryPull, TensorProduct.mapL_tmul]

end

variable {B : OpenSubgroup K} (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

abbrev shiftE (z : TimeGroup B) : H.RE E 1 →L[ℂ] H.RE E 1 :=
  H.pullRE (shift (TimeGroup.incl B z)) (E.ρ z⁻¹)

lemma shiftE_feedIn (d z) (x : H.coeff d B E) :
    H.shiftE E z (H.feedIn E d x) =
      H.feedIn E d ((H.coeff d B E).ρ z⁻¹ x) := by
  rw [shiftE, coeff_ρ, map_inv (TimeGroup.incl B), shift_feedIn]

lemma feedOut_shiftE (d z x) :
    H.feedOut E d (H.shiftE E z x) =
      (H.coeff d B E).ρ z⁻¹ (H.feedOut E d x) := by
  rw [shiftE, coeff_ρ, map_inv (TimeGroup.incl B), feedOut_shift]


abbrev turnE (r : Fin 1 → B) : H.RE E 1 →L[ℂ] H.RE E 1 :=
  H.pullRE (roll B r) (atLeg E 0 r)

omit [FiniteDimensional ℂ E] in
lemma turnE_shift (r) : H.turnE E r = H.shiftE E (atZero (r 0)) := by
  rw [turnE, roll_unary]; rfl

omit [FiniteDimensional ℂ E] in
lemma turnE_one : H.turnE E 1 = .id ℂ _ := by
  rw [turnE, roll_one, atLeg_one, pullRE_id]

def flowIn (d) : H.flow d B E →L[ℂ] H.RE E 1 :=
  (H.feedIn E d).comp (Submodule.subtypeL (H.coeff d B E).field)

lemma flowIn_eq (d x) :
    H.flowIn E d x = H.feedIn E d x.val := rfl

lemma shiftE_flowIn (d z x) :
    H.shiftE E z (H.flowIn E d x) =
      H.flowIn E d ((H.flow d B E).ρ z.1 x) := by
  rw [flowIn_eq, flowIn_eq, shiftE_feedIn]
  rw [← (H.coeff d B E).flow_eq z]

lemma turnE_flowIn (r d x) :
    H.turnE E r (H.flowIn E d x) = H.flowIn E d x := by
  rw [turnE_shift, shiftE_flowIn, show (atZero (r 0)).1 = 1 from rfl, map_one]; rfl

def flowOut (d) : H.RE E 1 →L[ℂ] H.flow d B E :=
  (H.coeff d B E).field.orthogonalProjectionOnto.comp (H.feedOut E d)


lemma flowOut_in (d x) :
    H.flowOut E d (H.flowIn E d x) = x := by
  rw [flowIn_eq, flowOut, ContinuousLinearMap.comp_apply, feedOut_in]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

lemma flowOut_eq (d) {x} (hx : ∀ r, H.turnE E r x = x) :
    (H.flowOut E d x).val = H.feedOut E d x := by
  have h : H.feedOut E d x ∈ (H.coeff d B E).field := by
    rw [HilbRep.mem_field]
    intro k
    have hr := hx (fun _ => k⁻¹)
    rw [turnE_shift] at hr
    rw [show (1,k) = (atZero k⁻¹)⁻¹ by simp [atZero], ← feedOut_shiftE, hr]
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (K := (H.coeff d B E).field) ⟨_,h⟩)

abbrev flowLegs : Legs (H.RE E 1) where
  gr d := H.flow d B E
  i := H.flowIn E
  p := H.flowOut E

lemma flowLegs_restricts : (H.flowLegs E).Restricts (H.legsE E) (H.turnE E) where
  invariant := H.turnE_flowIn E
  eq d x hx := by
    exact congrArg (H.feedIn E d) (H.flowOut_eq E _ hx)

lemma flowLegs_split : (H.flowLegs E).Split where
  left_inv := H.flowOut_in E
  disjoint {d e} hne x := by
    have h : H.feedOut E e (H.flowIn E d x) = 0 :=
      (H.presents_legsE E).split.disjoint hne x.val
    change H.flowOut E e (H.flowIn E d x) = 0
    rw [flowOut, ContinuousLinearMap.comp_apply, h, map_zero]

lemma homog_flowIn (d : Fin 3) (x) :
    (H.grE E 1).Homog d.val (H.flowIn E d x) :=
  H.homog_feedIn E d _

lemma flowIn_mem (d : Fin 3) (x) :
    H.flowIn E d x ∈ H.invarPiece (roll B) (atLeg E (0:Fin 1)) d.val := by
  rw [mem_invarPiece, mem_invar]
  exact ⟨H.homog_flowIn E d x, fun r => H.turnE_flowIn E r d x⟩

/-- Field flow space identified with unary fixed-grade classes. -/
def flowEquiv (d : Fin 3) :
    H.flow d B E ≃L[ℂ] H.invarPiece (roll B) (atLeg E (0:Fin 1)) d.val :=
  .equivOfInverse' ((H.flowIn E d).codRestrict _ (H.flowIn_mem E d))
    ((H.flowOut E d).comp (Submodule.subtypeL _))
    (ContinuousLinearMap.ext fun x => Subtype.ext (by
      have hx := x.prop
      rw [mem_invarPiece, mem_invar] at hx
      change H.flowIn E d (H.flowOut E d x.val) = x.val
      rw [flowIn_eq, H.flowOut_eq E _ hx.2, feedIn_out, hx.1.proj_self]))
    (ContinuousLinearMap.ext (H.flowOut_in E d))

lemma flowEquiv_val (d x) : (H.flowEquiv E d x).val = H.flowIn E d x := rfl

variable [IsTopologicalGroup K] [BaireSpace (TimeGroup B)]
open scoped HilbRep

/-- Cup product on unary classes gives the pairing on the harmonic side. -/
lemma pairE_feedIn (n) (d : Fin 3)
    (x : H.coeff d B E) (y : H.coeff d.rev B E.dual) :
    H.pairE E n (H.feedIn E d x) (H.feedIn E.dual d.rev y) =
      H.pd d B E n x y := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k =>
    rw [map_add, map_add, add_apply, h, k]
    simp [pd, pair, inner_add_left, mul_add]
  | tmul x v =>
    induction y using TensorProduct.inductionOn with
    | add _ _ h k =>
      rw [map_add, map_add, h, k]
      simp [pd, pair, inner_add_right, mul_add]
    | tmul y w =>
      rw [pd_tmul, feedIn_tmul, feedIn_tmul, pairE_tmul, top_gradeIn]
      rw [mul_comm (H.cupCoeff d x y)]

lemma pairE_flowIn (n d x y) :
    H.pairE E n (H.flowIn E d x) (H.flowIn E.dual d.rev y) =
      H.pd d B E n x.val y.val :=
  H.pairE_feedIn E n d x.val y.val

end OAI.NumberTheory.Langlands.Harmonic
