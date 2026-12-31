module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetBundle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Cloth

/-!
# Sections of a finite free module
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}


variable {ι j n : Type}
abbrev Scalar (X : D.Test) := C(X.base.space,ℂ)
abbrev Vector (X : D.Test) (ι : Type) := ULift.{1} C(X.base.space,ι → ℂ)


namespace Vector

open scoped Matrix

def pull (f : X ⟶ Y) (v : Vector Y ι) : Vector X ι :=
  ⟨v.down.comp (locMap f)⟩

def const (X : D.Test) (v : ι → ℂ) : Vector X ι := ⟨.const _ v⟩

theorem ext {u v : Vector X ι} (h : ∀ x, u.down x = v.down x) : u = v :=
  ULift.ext _ _ (ContinuousMap.ext h)

@[simp] theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (v : Vector Z ι) :
    pull (f ≫ g) v = pull f (pull g v) := by
  simp [pull]

@[simp] theorem pull_id (v : Vector X ι) : pull (𝟙 X) v = v := by
  simp [pull]

def coeff (v : Vector X ι) (i : ι) : Scalar X :=
  ⟨fun x => v.down x i,(continuous_apply i).comp v.down.continuous⟩

variable [Fintype ι]

def useMat (a : C(X.base.space, Matrix j ι ℂ)) :
    Vector X ι →ₗ[Scalar X] Vector X j where
  toFun v := ⟨⟨fun x => a x *ᵥ v.down x, a.continuous.matrix_mulVec v.down.continuous⟩⟩
  map_add' _ _ := ext fun _ => Matrix.mulVec_add ..
  map_smul' c v := ext fun x => Matrix.mulVec_smul (a x) (c x) (v.down x)

@[simp] theorem useMat_down (a : C(X.base.space, Matrix j ι ℂ)) (v : Vector X ι) (x) :
    (useMat a v).down x = a x *ᵥ v.down x := rfl


variable [DecidableEq ι]

theorem expand (v : Vector X ι) :
    ∑ i, coeff v i • const X (Pi.single i 1) = v := by
  apply ext
  intro x
  let e : Vector X ι →+ (ι → ℂ) := ⟨⟨fun v => v.down x, rfl⟩,fun _ _ => rfl⟩
  change e _ = _
  rw [map_sum]
  change ∑ i, v.down x i • Pi.single i (1 : ℂ) = _
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

def matrix (f : Vector X ι →ₗ[Scalar X] Vector X j) :
    C(X.base.space, Matrix j ι ℂ) :=
  ⟨fun x => .of fun k i => (f (const _ (Pi.single i 1))).down x k,
    continuous_matrix fun k _ => (continuous_apply k).comp
      (f _).down.continuous⟩

theorem app_eq (f : Vector X ι →ₗ[Scalar X] Vector X j) (v : Vector X ι) (x) :
    (f v).down x = matrix f x *ᵥ v.down x := by
  have h (i) : f (const _ (Pi.single i 1)) =
      useMat (matrix f) (const _ (Pi.single i 1)) :=
    ext fun y => (Matrix.mulVec_single_one (matrix f y) i).symm
  have h' : f v = useMat (matrix f) v := by
    rw [← expand v]
    simp only [map_sum, map_smul, h]
  rw [h',useMat_down]


theorem mxext (x : X.base.space) {a b : Matrix j ι ℂ}
    (h : ∀ v : Vector X ι, a *ᵥ v.down x = b *ᵥ v.down x) : a = b :=
  Matrix.ext_of_mulVec_single fun i => h (const X (Pi.single i 1))

theorem matrix_inv_mul [Fintype j] [DecidableEq j]
    (e : Vector X ι ≃ₗ[Scalar X] Vector X j) (x) :
    matrix e.symm.toLinearMap x * matrix e.toLinearMap x = 1 := by
  apply mxext x
  intro v
  rw [← Matrix.mulVec_mulVec, ← app_eq, ← app_eq]
  simp

theorem rank [Fintype j] [DecidableEq j] (e : Vector X ι ≃ₗ[Scalar X] Vector X j)
    (x : X.base.space) : Fintype.card ι = Fintype.card j := by
  have h' : matrix e.toLinearMap x * matrix e.symm.toLinearMap x = 1 :=
    matrix_inv_mul e.symm x
  let E : (ι → ℂ) ≃ₗ[ℂ] (j → ℂ) := {
    toFun v := matrix e.toLinearMap x *ᵥ v
    invFun v := matrix e.symm.toLinearMap x *ᵥ v
    left_inv v := by beta_reduce; rw [Matrix.mulVec_mulVec,matrix_inv_mul,Matrix.one_mulVec]
    right_inv v := by beta_reduce; rw [Matrix.mulVec_mulVec,h',Matrix.one_mulVec]
    map_add' := Matrix.mulVec_add _
    map_smul' := Matrix.mulVec_smul _
  }
  simpa only [Module.finrank_pi] using E.finrank_eq


def gl (e : Vector X ι ≃ₗ[Scalar X] Vector X ι) :
    C(X.base.space,FrameGL ι) :=
  ⟨fun x => ⟨matrix e.toLinearMap x, matrix e.symm.toLinearMap x,
      matrix_inv_mul e.symm x, matrix_inv_mul e x⟩,
    Units.continuous_iff.mpr ⟨(matrix _).continuous,(matrix _).continuous⟩⟩

def valMat (a : C(X.base.space,FrameGL ι)) : C(X.base.space,Matrix ι ι ℂ) :=
  ⟨fun x => (a x).val, Units.continuous_val.comp a.continuous⟩

def shift (a : C(X.base.space,FrameGL ι)) : Vector X ι ≃ₗ[Scalar X] Vector X ι where
  __ := useMat (valMat a)
  invFun v := useMat (valMat a⁻¹) v
  left_inv v := ext fun x => by
    change (a x)⁻¹.val *ᵥ (a x).val *ᵥ v.down x = _
    rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  right_inv v := ext fun x => by
    change (a x).val *ᵥ (a x)⁻¹.val *ᵥ v.down x = _
    rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]

@[simp] theorem shift_down (a : C(X.base.space,FrameGL ι)) (v : Vector X ι) (x) :
    (shift a v).down x = (a x).val *ᵥ v.down x := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem pull_down (f : X ⟶ Y) (v : Vector Y ι) (x) :
    (pull f v).down x = v.down (locMap f x) := rfl


/-- Shift naturality with general linear map when known on the top test. -/
theorem shift_eq (e : Vector Y ι ≃ₗ[Scalar Y] Vector Y ι) (f : X ⟶ Y)
    (d : Vector X ι ≃ₗ[Scalar X] Vector X ι)
    (nat : ∀ v, pull f (e v) = d (pull f v)) (u : Vector X ι) :
    shift ((gl e).comp (locMap f)) u = d u := by
  refine ext fun x => ?_
  have h : matrix e.toLinearMap (locMap f x) = matrix d.toLinearMap x := by
    refine mxext (locMap f x) fun v => ?_
    rw [← app_eq]
    change (pull f (e v)).down x = _
    rw [nat]
    exact app_eq d.toLinearMap (pull f v) x
  change matrix e.toLinearMap (locMap f x) *ᵥ u.down x = _
  rw [h, ← app_eq]
  rfl

theorem shift_ext {a b : C(X.base.space,FrameGL ι)}
    (h : ∀ v : Vector X ι, shift a v = shift b v) : a = b := by
  refine ContinuousMap.ext fun x => Units.ext (mxext x fun v => ?_)
  rw [← shift_down, ← shift_down,h]

def relabel (e : j ≃ ι) : Vector X ι ≃ₗ[Scalar X] Vector X j where
  toFun v := ⟨⟨fun x k => v.down x (e k),continuous_pi fun _ =>
    (continuous_apply _).comp v.down.continuous⟩⟩
  invFun v := ⟨⟨fun x i => v.down x (e.symm i),continuous_pi fun _ =>
    (continuous_apply _).comp v.down.continuous⟩⟩
  left_inv v := ext fun x => funext fun i => congrArg (v.down x) (e.apply_symm_apply i)

  right_inv v := ext fun x => funext fun k => congrArg (v.down x) (e.symm_apply_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Vector
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
