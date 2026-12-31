module

public import OAI.NumberTheory.Langlands.Harmonic.Pairs
public import OAI.NumberTheory.Langlands.Schatten.TC

/-!
# Model kernel action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena PTensor HeckeLFunctions Schatten

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- The operator of a mixed tensor. -/
def mixedAct : H ⊗π[ℂ] H →L[ℂ] H →L[ℂ] H :=
  PTensor.lift ((ContinuousLinearMap.smulRightL ℂ _ _).comp H.quat.omega.flip)

lemma mixedAct_tmul (u v x) :
    H.mixedAct (u ⊗πₜ[ℂ] v) x = H.quat.omega x u • v := by
  rw [mixedAct,lift_tmul]; rfl

/-- Input on trace class operators and projective tensor product. -/
def MixedTrace : Prop :=
  ∃ e : H ⊗π[ℂ] H ≃ₗᵢ[ℂ] TC ℂ H H, ∀ t, (e t).val = H.mixedAct t

namespace MixedTrace

variable {H}

lemma nuclear (h : H.MixedTrace) (t) : IsTraceClass (H.mixedAct t) := by
  obtain ⟨e, he⟩ := h
  rw [← he]
  exact TC.isTraceClass _

lemma injective (h : H.MixedTrace) : Function.Injective H.mixedAct := by
  obtain ⟨e, he⟩ := h
  intro x y hxy
  have : (e x).val = (e y).val := by rwa [he, he]
  apply e.injective
  exact StrongerNorm.Space.ext this

lemma onto (h : H.MixedTrace) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ∃ t, H.mixedAct t = T := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm hT.toTC, by rw [← he,e.apply_symm_apply]; rfl⟩

lemma norm (h : H.MixedTrace) (t) : traceNorm (H.mixedAct t) = ‖t‖ := by
  obtain ⟨e, he⟩ := h
  rw [← he, TC.traceNorm_val, e.norm_map]

end MixedTrace

/-- Integration on the first leg of the square. -/
def overFirst : H.R 2 →L[ℂ] H.unary :=
  Arena.lift ((ContinuousLinearMap.lsmul ℂ ℂ).comp H.q.top)

lemma overFirst_box (x y : H.unary) :
    H.overFirst (box x y) = H.q.top x • y := by
  exact Arena.lift_box ((ContinuousLinearMap.lsmul ℂ ℂ).comp H.q.top) x y

open ContinuousLinearMap (compL)

/-- The left kernel action. -/
def squareAct : H.R 2 →L[ℂ] H.unary →L[ℂ] H.unary :=
  ((compL ℂ _ _ _ H.overFirst).comp
    ((H.R 2).mul.comp (left H.unary H.unary).L)).flip

lemma squareAct_apply (k x) :
    H.squareAct k x = H.overFirst (left H.unary H.unary x * k) := rfl

lemma squareAct_box (y z x : H.unary) :
    H.squareAct (box y z) x = H.q.top (x*y) • z := by
  rw [squareAct_apply,left_mul_box,overFirst_box]

lemma squareAct_e0 (x) : H.squareAct (H.e 0) x = H.q.aug x • (1:H.unary) := by
  rw [show H.e (0 : Fin 2) = box H.ornt 1 from rfl, squareAct_box]
  simp [H.top_mul]

lemma squareAct_e1 (x) : H.squareAct (H.e 1) x = H.q.top x • H.ornt := by
  rw [show H.e (1 : Fin 2) = box 1 H.ornt from rfl, squareAct_box,mul_one]

lemma mixed_two_tmul (u v) :
    H.mixed PairIdx.two (u ⊗πₜ[ℂ] v) = box (H.q.form u) (H.q.form v) := by
  rw [mixed_tmul]
  exact left_right ..

lemma squareAct_mixed (t x) :
    H.squareAct (H.mixed PairIdx.two t) x = H.q.form (H.mixedAct t (H.q.mid x)) := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul u v =>
    rw [mixed_two_tmul,squareAct_box,mixedAct_tmul,map_smul]
    simp [H.top_mul]

lemma realizeR_two (c) :
    H.realizeR 2 c =
      c.1 0 • H.e 0 + c.1 1 • H.e 1 + H.mixed PairIdx.two (c.2 PairIdx.two) := by
  rw [realizeR_apply, Fin.sum_univ_two, Fintype.sum_unique]
  rfl

lemma squareAct_coords [Nontrivial H] {k} (hk : (H.R 2).gr.Homog 2 k) (x) :
    H.q.aug (H.squareAct k x) = H.oneCoord 0 k * H.q.aug x ∧
    H.q.top (H.squareAct k x) = H.oneCoord 1 k * H.q.top x ∧
    H.q.mid (H.squareAct k x) = H.mixedAct (H.twoCoord PairIdx.two k) (H.q.mid x) := by
  have he :
      H.squareAct k x =
        (H.oneCoord 0 k * H.q.aug x) • (1:H.unary) +
        (H.oneCoord 1 k * H.q.top x) • H.ornt +
        H.q.form (H.mixedAct (H.twoCoord PairIdx.two k) (H.q.mid x)) := by
    conv_lhs => rw [← H.realize_observe hk,realizeR_two]
    simp [squareAct_e0,squareAct_e1,squareAct_mixed,smul_smul]
  rw [he]
  simp

/-- Topological isomorphism of the square's degree two with two scalars and a
trace-class operator. -/
lemma exists_squareEquiv [Nontrivial H] (h : H.MixedTrace) :
    ∃ e : ((H.R 2).gr.piece 2) ≃L[ℂ] ((Fin 2 → ℂ) × TC ℂ H H),
      ∀ k, (∀ i, (e k).1 i = H.oneCoord i k) ∧
        (e k).2.val = H.mixedAct (H.twoCoord PairIdx.two k) := by
  obtain ⟨e,he⟩ := h
  let c : (PairIdx 2 → H ⊗π[ℂ] H) ≃L[ℂ] (H ⊗π[ℂ] H) := {
    toFun := fun f => f PairIdx.two
    invFun := fun x _ => x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun f => funext fun i => congrArg f (Subsingleton.elim _ _)
    right_inv := fun _ => rfl
  }
  refine ⟨(H.pairEquiv 2).trans (.prodCongr (.refl _ _) (c.trans e.toContinuousLinearEquiv)),
    fun k => ⟨fun i => rfl, ?_⟩⟩
  exact he _

end OAI.NumberTheory.Langlands.Harmonic
