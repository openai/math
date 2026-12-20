module

public import OAI.NumberTheory.RankCircuits.LT.Outer.GoodOne
public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

open Gal
open scoped Matrix

variable {F : Type} [CommRing F]

lemma ch (x : Mat F) :
    x ^ 2 = x.trace • x - x.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

lemma trace_square (x : Mat F) :
    (x ^ 2).trace = x.trace ^ 2 - 2*x.det := by
  rw [ch]; simp [pow_two,mul_comm (2:F)]

/-- The skein identity for matrices. -/
lemma skein (x y z : Mat F) (hz : y*z = 1) :
    x.trace*y.trace = (x*y).trace + y.det*(x*z).trace := by
  have e := congrArg (fun r => (x*r*z).trace) (ch y)
  simp [pow_two,mul_sub,sub_mul,mul_assoc,hz] at e
  rw [e]
  ring

abbrev F3 := ZMod 3
abbrev Cube := (Mat F3)ˣ

def det3 : Cube →* F3 := Matrix.detMonoidHom.comp (Units.coeHom _)
def tr3 (x : Cube) : F3 := x.val.trace

lemma det3_eq (x : Cube) : det3 x = x.val.det := rfl

lemma tr3_conj (x y : Cube) : tr3 (x*y*x⁻¹) = tr3 y := by
  rw [tr3,Units.val_mul,Matrix.trace_mul_comm,← Units.val_mul, inv_mul_cancel_left]; rfl

lemma det3_conj (x y : Cube) : det3 (x*y*x⁻¹) = det3 y := by
  rw [map_mul,mul_comm,← map_mul, inv_mul_cancel_left]

def Scalar (x : Cube) := x = 1 ∨ x = -1

def Quarter (x : Cube) := det3 x = 1 ∧ tr3 x = 0

private lemma quarter_pair :
    ∀ a b c : F3, a * -a - b*c = 1 →
    ∀ u v w : F3, u * -u - v*w = 1 →
    a*u + b*w + (c*v + (-a)*(-u)) = 0 ∨
    (a = u ∧ b = v ∧ c = w) ∨
    (a = -u ∧ b = -v ∧ c = -w) := by decide

variable {x y : Cube}

@[simp] lemma det3_neg (x : Cube) : det3 (-x) = det3 x := by
  simp [det3_eq,Matrix.det_neg]
@[simp] lemma tr3_neg (x : Cube) : tr3 (-x) = -tr3 x := by simp [tr3]

lemma neg_cube_ne (x : Cube) : -x ≠ x := by
  intro h
  have := congrArg (fun y : Cube => (y*x⁻¹).val 0 0) h
  simp at this
  exact (by decide : (-1:F3) ≠ 1) this

lemma Scalar.det (h : Scalar x) : det3 x = 1 := by rcases h with rfl|rfl <;> simp

lemma Quarter.neg (h : Quarter x) : Quarter (-x) := by simp [Quarter,h.1,h.2]

lemma Quarter.mul_self (h : Quarter x) : x*x = -1 := by
  apply Units.ext
  rw [Units.val_mul, ← pow_two,ch, ← det3_eq,show _ = _ from h.1,show x.val.trace = 0 from h.2]

  simp

lemma Quarter.inv (h : Quarter x) : x⁻¹ = -x := by
  rw [inv_eq_iff_mul_eq_one]; simp [h.mul_self]

lemma Quarter.not_scalar (h : Quarter x) : ¬Scalar x := by
  intro hx
  have := h.mul_self
  rcases hx with rfl|rfl <;> simp at this <;> exact neg_cube_ne _ this.symm

lemma Quarter.prod (h : Quarter x) (k : Quarter y) :
    x = y ∨ x = -y ∨ Quarter (x*y) := by
  rcases h with ⟨hx,tx⟩
  rcases k with ⟨hy,ty⟩
  have d : det3 (x*y) = 1 := by rw [map_mul,hx,hy,mul_one]
  rw [tr3,Matrix.trace_fin_two, add_comm, add_eq_zero_iff_eq_neg] at tx ty
  rw [det3_eq, Matrix.det_fin_two,tx] at hx
  rw [det3_eq, Matrix.det_fin_two,ty] at hy
  rcases quarter_pair _ _ _ hx _ _ _ hy with e | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · right; right; refine ⟨d,?_⟩
    simpa [tr3,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,tx,ty] using e
  · left; ext i j
    fin_cases i <;> fin_cases j <;> simp [tx,ty,a,b,c]
  · right; left; ext i j
    fin_cases i <;> fin_cases j <;> simp [tx,ty,a,b,c]

lemma Quarter.anti (h : Quarter x) (k : Quarter y) (p : Quarter (x*y)) :
    y*x = -(x*y) := by
  rw [← p.inv, mul_inv_rev, k.inv,h.inv, neg_mul_neg]

lemma Quarter.parallel (h : Quarter x) (k : Quarter y) (e : x*y = y*x) :
    x = y ∨ x = -y := by
  rcases h.prod k with r|r|p
  · exact Or.inl r
  · exact Or.inr r
  · exact (neg_cube_ne _ ((h.anti k p).symm.trans e.symm)).elim

def palm : Subgroup Cube where
  carrier := {x | Scalar x ∨ Quarter x}
  one_mem' := Or.inl (Or.inl rfl)
  mul_mem' := by
    rintro x y (r|h) (s|k)
    · left; rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> simp [Scalar]
    · right; rcases r with rfl|rfl
      · rwa [one_mul]
      · simpa using k.neg
    · right; rcases s with rfl|rfl
      · rwa [mul_one]
      · simpa using h.neg
    rcases h.prod k with rfl | rfl | p
    · left; exact Or.inr h.mul_self
    · left; exact Or.inl (by rw [neg_mul,k.mul_self,neg_neg])
    · right; exact p
  inv_mem' := by
    rintro x (r|h)
    · left; rcases r with rfl|rfl <;> simp [Scalar]
    · right; rw [h.inv]; exact h.neg

instance : palm.Normal := by
  constructor
  rintro x (r|h) y
  · left; rcases r with rfl|rfl <;> simp [Scalar]
  · right; rw [Quarter,det3_conj,tr3_conj]; exact h

lemma palm_det (h : x ∈ palm) : det3 x = 1 := h.elim Scalar.det And.left

lemma outside_square (d : det3 x = -1) : x^2 = 1 ∨ Quarter (x^2) := by
  by_cases t : x.val.trace = 0
  · left; apply Units.ext; simp [ch,t, ←det3_eq,d]
  right; refine ⟨by simp [d], ?_⟩
  rw [tr3,Units.val_pow_eq_pow_val,trace_square, ← det3_eq,d]
  rcases (signs _).resolve_left t with e|e <;> rw [e] <;> decide

lemma inside_cube (d : det3 x = 1) (h : x ∉ palm) : Scalar (x^3) := by
  have t : x.val.trace ≠ 0 := fun u => h (Or.inr ⟨d,u⟩)
  have sq : x.val^2 = x.val.trace • x.val - 1 := by
    rw [ch, ← det3_eq, d,one_smul]
  rcases (signs _).resolve_left t with e|e
  · right
    apply Units.ext
    rw [e,one_smul] at sq
    rw [Units.val_pow_eq_pow_val,pow_succ,sq,sub_mul,←pow_two,sq]
    simp
  · left
    apply Units.ext
    rw [e,neg_one_smul] at sq
    rw [Units.val_pow_eq_pow_val,pow_succ,sq,sub_mul,neg_mul,←pow_two,sq]
    simp

private def shear (a : F3) : Cube where
  val := !![1,a;0,1]
  inv := !![1,-a;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

private lemma chart (d : det3 x = 1) : ∃ a, x * shear a ∈ palm := by
  by_cases c : x.val 1 0 = 0
  · rw [det3_eq,Matrix.det_fin_two,c,mul_zero,sub_zero] at d
    have nz := left_ne_zero_of_mul (d.symm ▸ one_ne_zero)
    rcases (signs (x.val 0 0)).resolve_left nz with e|e
    · rw [e,one_mul] at d
      refine ⟨-(x.val 0 1), Or.inl (Or.inl ?_)⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_two,c,e,d]
    · rw [e,neg_one_mul,neg_eq_iff_eq_neg] at d
      refine ⟨x.val 0 1, Or.inl (Or.inr ?_)⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_two,c,e,d]
  refine ⟨-x.val.trace / x.val 1 0, Or.inr ⟨?_,?_⟩⟩
  · rw [map_mul,d,one_mul,det3_eq]; simp [shear,Matrix.det_fin_two]
  · simp [tr3,shear,Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      mul_div_cancel₀ _ c]

lemma palm_three (dx : det3 x = 1) (dy : det3 y = 1)
    (hx : x ∉ palm) (hy : y ∉ palm) : x*y ∈ palm ∨ x*y⁻¹ ∈ palm := by
  obtain ⟨a,ha⟩ := chart dx
  obtain ⟨b,hb⟩ := chart dy
  have z : shear 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [shear]
  have an : a ≠ 0 := by rintro rfl; rw [z,mul_one] at ha; contradiction
  have bn : b ≠ 0 := by rintro rfl; rw [z,mul_one] at hb; contradiction
  have two : b = a ∨ b = -a := by
    rcases (signs _).resolve_left an with rfl|rfl <;>
      rcases (signs _).resolve_left bn with rfl|rfl <;> simp
  rcases two with rfl | rfl
  · right
    simpa [mul_assoc] using palm.mul_mem ha (palm.inv_mem hb)
  · left
    have rot : shear (-a)*y ∈ palm := by
      simpa [mul_assoc] using Subgroup.Normal.conj_mem (H := palm) inferInstance _ hb (shear (-a))
    have inv : shear (-a) = (shear a)⁻¹ := Units.ext rfl
    simpa [mul_assoc, inv] using palm.mul_mem ha rot

end OAI.NumberTheory.RankCircuits.LT.Outer
