module
public import OAI.NumberTheory.RankCircuits.Crystal.Maneuver

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

/-! Moderate matrix congruence. -/

namespace Foggy

lemma nn (x : ℂˢ) : 0 ≤ hnorm x := by standardize; exact norm_nonneg _
lemma sum (x y : ℂˢ) : hnorm (x+y) ≤ hnorm x + hnorm y := by standardize; exact norm_add_le ..
lemma mul (x y : ℂˢ) : hnorm (x*y) = hnorm x * hnorm y := by standardize; exact norm_mul ..
lemma sub (x y : ℂˢ) : hnorm (x-y) ≤ hnorm x + hnorm y := by standardize; exact norm_sub_le ..
lemma diff (x y : ℂˢ) : |hnorm x - hnorm y| ≤ hnorm (x-y) := by
  standardize; exact abs_norm_sub_norm_le ..
lemma zero : hnorm (0 : ℂˢ) = 0 := by standardize; simp
lemma one : hnorm (1 : ℂˢ) = 1 := by standardize; simp
lemma neg (x : ℂˢ) : hnorm (-x) = hnorm x := by standardize; simp
lemma inv (x : ℂˢ) : hnorm x⁻¹ = (hnorm x)⁻¹ := by standardize; simp
lemma real (x : ℝˢ) : hnorm (x : ℂˢ) = |x| := by standardize; simp
lemma zero_iff (x : ℂˢ) : hnorm x = 0 ↔ x = 0 := by standardize; simp

attribute [scoped trop_trigger NSA.hnorm] nn sum mul sub zero one neg inv real

end Foggy
open scoped Foggy

@[trop_unfold] def NearSide (r : ℝˢ) (x y : ℂˢ) : Prop :=
  hnorm y ≼ₐ[r] 1 ∧ hnorm (x-y) ≺ₐ[r] 1

variable {x y z w : ℂˢ} {r : ℝˢ}

lemma NearSide.left (h : NearSide r x y) : hnorm x ≼ₐ[r] 1 := by
  trop [Foggy.diff x y]

lemma NearSide.refl (h : hnorm x ≼ₐ[r] 1) : NearSide r x x := by
  unfold NearSide; rw [sub_self]; trop

lemma NearSide.zero : NearSide r 0 0 := .refl (by trop)
lemma NearSide.one : NearSide r 1 1 := .refl (by trop)

lemma NearSide.neg (h : NearSide r x y) : NearSide r (-x) (-y) := by
  unfold NearSide
  rw [show -x - -y = -(x-y) by ring]
  trop

lemma NearSide.add (h : NearSide r x y) (k : NearSide r z w) :
    NearSide r (x+z) (y+w) := by
  unfold NearSide
  rw [show x+z-(y+w)=(x-y)+(z-w) by ring]
  trop

lemma NearSide.mul (h : NearSide r x y) (k : NearSide r z w) :
    NearSide r (x*z) (y*w) := by
  unfold NearSide
  rw [show x*z-y*w=x*(z-w)+(x-y)*w by ring]
  trop [h.left]

abbrev RealM := HMatrix Legs Legs ℝ
abbrev PlaneM := HMatrix Legs Legs ℂ

def Mesh (r : ℝˢ) (X Y : PlaneM) : Prop :=
  ∀ i j, NearSide r (X i j) (Y i j)

variable {X Y Z V : PlaneM}

lemma Mesh.refl (h : ∀ i j, hnorm (X i j) ≼ₐ[r] 1) : Mesh r X X :=
  fun i j => .refl (h i j)

lemma Mesh.mul (h : Mesh r X Y) (k : Mesh r Z V) :
    Mesh r (X*Z) (Y*V) := by
  intro i j
  have e (X Y : PlaneM) : (X*Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
    standardize; rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e, e]
  exact ((h _ _).mul (k _ _)).add ((h _ _).mul (k _ _))

lemma Mesh.smul (h : Mesh r X Y) (k : NearSide r x y) :
    Mesh r (x • X) (y • Y) := by
  intro i j
  rw [HMatrix.smul_apply, HMatrix.smul_apply]
  exact k.mul (h ..)

lemma Mesh.descend {s} (h : Mesh r X Y) (d : Mesh s Y Y)
    (h' : s ≼ₐ[r] 1) : Mesh s X Y := by
  intro i j
  trop [h i j, d i j]

abbrev PlaneV := Legs ⟶ᵢ ℂˢ

@[internal] def incM (A : RealM) : PlaneM := ★(A.map Complex.ofRealHom)
lemma incM_apply (A : RealM) (i j) : incM A i j = A i j := by standardize; rfl
lemma incM_mul (A B : RealM) : incM (A*B) = incM A * incM B := by
  standardize; exact Matrix.map_mul ..
lemma incM_one : incM 1 = 1 := by standardize; exact Matrix.map_one _ (map_zero _) (map_one _)
lemma det_incM (A : RealM) : hdet (incM A) = hdet A := by
  standardize; exact (RingHom.map_det ..).symm

@[internal] def diagM (u : PlaneV) : PlaneM := ★(Matrix.diagonal u)

lemma diagM_left (u : PlaneV) (X : PlaneM) (i j) :
    (diagM u * X) i j = u i * X i j := by standardize; exact Matrix.diagonal_mul ..
lemma diagM_right (X : PlaneM) (u : PlaneV) (i j) :
    (X * diagM u) i j = X i j * u j := by standardize; exact Matrix.mul_diagonal ..
lemma diagM_comm (u v : PlaneV) : Commute (diagM u) (diagM v) := by
  change _ * _ = _ * _
  standardize
  simp [mul_comm]

@[internal] def recipV (u : PlaneV) : PlaneV := ★(fun i => (u i)⁻¹)
lemma recipV_apply (u : PlaneV) (i) : recipV u i = (u i)⁻¹ := by standardize; rfl

lemma diagM_cancel {u : PlaneV} (h : ∀ i, u i ≠ 0) :
    diagM u * diagM (recipV u) = 1 := by
  standardize with h
  simp [h]
lemma diagM_cancel' {u : PlaneV} (h : ∀ i, u i ≠ 0) :
    diagM (recipV u) * diagM u = 1 := by rw [(diagM_comm ..).eq, diagM_cancel h]

lemma Mesh.diag {u v : PlaneV} (h : ∀ i, NearSide r (u i) (v i)) :
    Mesh r (diagM u) (diagM v) := by
  intro i j
  by_cases e : i=j
  · subst j
    have e (u : PlaneV) : diagM u i i = u i := by standardize; simp
    rw [e,e]; exact h i
  · have e (u : PlaneV) : diagM u i j = 0 := by standardize with e; simp [e]
    rw [e,e]; exact .zero

@[internal] def wrap (u v : PlaneV) (X : PlaneM) : PlaneM :=
  diagM u * X * diagM (recipV v)

variable {u v s t : PlaneV}

lemma wrap_apply (u v X i j) :
    wrap u v X i j = (u i / v j) * X i j := by
  rw [wrap, diagM_right, diagM_left, recipV_apply]; ring

lemma wrap_comm (u v s t X) :
    wrap u v (wrap s t X) = wrap s t (wrap u v X) := by
  apply HMatrix.ext; intro i j
  simp only [wrap_apply]
  ring

lemma wrap_smul (u v X) (x : ℂˢ) : wrap u v (x • X) = x • wrap u v X := by
  apply HMatrix.ext; intro i j
  simp only [wrap_apply, HMatrix.smul_apply]
  ring

lemma wrap_mul (h : ∀ i, v i ≠ 0) :
    wrap u v X * wrap v t Y = wrap u t (X*Y) := by
  simp only [wrap, mul_assoc]
  rw [← mul_assoc (diagM (recipV v)), diagM_cancel' h, one_mul]

lemma wrap_det (u v X) :
    hdet (wrap u v X) = u 0 * u 1 / (v 0 * v 1) * hdet X := by
  standardize
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp [div_eq_mul_inv]
  ring

lemma wrap_cancel (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    wrap u v (wrap (recipV u) (recipV v) X) = X := by
  simp only [wrap, show recipV (recipV v) = v by standardize; simp, mul_assoc]
  rw [← mul_assoc, diagM_cancel hu, one_mul, diagM_cancel hv, mul_one]

@[trop_unfold] def Pearl (r : ℝˢ) (x : ℂˢ) : Prop :=
  hnorm x ≼ₐ[r] 1 ∧ 1 ≼ₐ[r] hnorm x

lemma Pearl.ne (h : Pearl r x) : x ≠ 0 :=
  (Foggy.zero_iff x).not.mp (by trop)

def Strand (r : ℝˢ) (u : PlaneV) : Prop :=
  ∀ i, Pearl r (u i)

lemma Strand.ne (h : Strand r u) (i) : u i ≠ 0 := (h i).ne

lemma Strand.recip (h : Strand r u) : Strand r (recipV u) := by
  intro i; rw [recipV_apply]; trop [h i]

lemma Mesh.wrap (h : Mesh r X Y) (hu : Strand r u) (hv : Strand r v) :
    Mesh r (wrap u v X) (wrap u v Y) :=
  .mul (.mul (.diag fun i => .refl (hu i).1) h)
    (.diag fun i => .refl (hv.recip i).1)

lemma Mesh.grow {s} (h : Mesh r X X) (h' : r ≼ₐ[s] 1) : Mesh s X X :=
  .refl fun i j => by trop [h i j]

@[internal] def slant (x : ℂˢ) : PlaneM := ★(!![1,0; x,1])

lemma slant_00 (x) : slant x 0 0 = 1 := by standardize; rfl
lemma slant_01 (x) : slant x 0 1 = 0 := by standardize; rfl
lemma slant_10 (x) : slant x 1 0 = x := by standardize; rfl
lemma slant_11 (x) : slant x 1 1 = 1 := by standardize; rfl

lemma wrap_slant (hu : ∀ i, u i ≠ 0) :
    wrap u u (slant x) = slant (u 1 / u 0 * x) := by
  apply HMatrix.ext; intro i j
  rcases legs_cases i with rfl|rfl <;> rcases legs_cases j with rfl|rfl <;>
    simp [wrap_apply, slant_00, slant_01, slant_10, slant_11, hu]

lemma Mesh.slant (h : NearSide r x y) : Mesh r (slant x) (slant y) := by
  intro i j
  rcases legs_cases i with rfl|rfl <;> rcases legs_cases j with rfl|rfl <;>
    simp only [slant_00, slant_01, slant_10, slant_11]
  · exact .one
  · exact .zero
  · exact h
  · exact .one
