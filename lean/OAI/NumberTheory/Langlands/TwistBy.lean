module

public import OAI.NumberTheory.Langlands.PTensor.FiniteSlice
public import Mathlib.Analysis.Complex.Basic

/-!
# Coefficient convention: twisting by a finite-dimensional complex space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open PTensor

/-- With finite-dimensional coefficient E. We use this linear-map convention to
simplify evaluations; every element resolves as a sum of pure tensors. -/
abbrev TwistBy (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type*) [AddCommGroup X] [Module ℂ X] :=
  (E →L[ℂ] ℂ) →ₗ[ℂ] X

namespace TwistBy

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

section
variable {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- Simultaneous substitution. -/
def map (e : E →L[ℂ] F) (f : X →ₗ[ℂ] Y) : TwistBy E X →ₗ[ℂ] TwistBy F Y where
  toFun v := f.comp (v.comp ((ContinuousLinearMap.compL ℂ _ _ _).flip e).toLinearMap)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

@[simp] lemma map_apply (e : E →L[ℂ] F) (f : X →ₗ[ℂ] Y) (v l) :
    map e f v l = f (v (l.comp e)) := rfl

lemma map_comp (g : F →L[ℂ] G) (h : Y →ₗ[ℂ] Z)
    (e : E →L[ℂ] F) (f : X →ₗ[ℂ] Y) :
    map (g.comp e) (h.comp f) = (map g h).comp (map e f) := rfl

lemma map_id : map (.id ℂ E) (LinearMap.id : X →ₗ[ℂ] X) = LinearMap.id := rfl

/-- Pure tensor. -/
def single : E →ₗ[ℂ] X →ₗ[ℂ] TwistBy E X where
  toFun e := (LinearMap.lsmul ℂ X |>.comp
    (ContinuousLinearMap.apply ℂ ℂ e).toLinearMap).flip
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [mul_smul]

@[simp] lemma single_apply (e : E) (x : X) (l) :
    single e x l = l e • x := rfl

lemma map_single (e : E →L[ℂ] F) (f : X →ₗ[ℂ] Y) (a x) :
    map e f (single a x) = single (e a) (f x) := by ext; simp

variable [FiniteDimensional ℂ E]

lemma sum_single {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E) (v : TwistBy E X) :
    ∑ i, single (b i) (v (coeff b i)) = v := by
  ext l
  simp only [LinearMap.sum_apply,single_apply, ← map_smul, ← map_sum]
  rw [sum_coeff]

@[elab_as_elim]
lemma induction {P : TwistBy E X → Prop} (v)
    (single : ∀ e x, P (single e x))
    (add : ∀ x y, P x → P y → P (x+y)) : P v := by
  rw [← sum_single (Module.finBasis ℂ E) v]
  exact Finset.sum_induction _ P add (by simpa using single 0 0) (fun i _ => single ..)

end

section
variable (E) [FiniteDimensional ℂ E]
  (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Compatibility with tensor notation. -/
def twistEquiv : E ⊗π[ℂ] X ≃ₗ[ℂ] TwistBy E X :=
  (leftSliceEquiv ℂ E X).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm

@[simp] lemma twistEquiv_apply (v l) :
    twistEquiv E X v l = leftSlice l v := rfl

@[simp] lemma twistEquiv_symm (h l) :
    leftSlice l ((twistEquiv E X).symm h) = h l := by
  rw [← twistEquiv_apply]
  simp

end

/-- Twists by the trivial coefficient are transparent. -/
def scalar (X : Type*) [AddCommGroup X] [Module ℂ X] :
    TwistBy ℂ X ≃ₗ[ℂ] X where
  toFun v := v (.id _ _)
  invFun := single 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext l
    rw [single_apply, ← map_smul]
    congr 1
    ext
    simp
  right_inv x := by simp

end TwistBy
end OAI.NumberTheory.Langlands
