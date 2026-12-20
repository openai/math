module
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Port
public import Mathlib.Data.Matrix.Basic

/-! Matrix operations for spectator ports. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Port
open Matrix

variable {S A B R : Type*} (x : Port S A)

section
variable [Zero R]

open Classical in
/--
Matrix on `S` varying only the indicated port. Each output row may
specify its own matrix on `A`; typically the matrix choice is free of `x`.
-/
def vary (M : S → Matrix A A R) : Matrix S S R :=
  of fun s t => if x.Fiber s t then M s (x.get s) (x.get t) else 0

/-- Inflate a matrix to the indicated port. -/
def infM (M : Matrix A A R) : Matrix S S R := x.vary (fun _ => M)

variable (M : S → Matrix A A R) {s t : S}

lemma vary_of_fiber (h : x.Fiber s t) :
    x.vary M s t = M s (x.get s) (x.get t) := by
  simp [vary, h]

lemma vary_of_not (h : ¬ x.Fiber s t) : x.vary M s t = 0 := by
  simp [vary, h]

lemma fiber_of_vary_ne (h : x.vary M s t ≠ 0) : x.Fiber s t :=
  of_not_not (fun he => h (x.vary_of_not _ he))

lemma vary_put (s : S) (a : A) :
    x.vary M s (x.put s a) = M s (x.get s) a := by
  rw [vary_of_fiber _ _ (fiber_put ..), get_put]

lemma vary_zero : x.vary (fun _ => (0 : Matrix A A R)) = 0 := by
  ext; simp [vary]

lemma vary_map {T : Type*} [Zero T] (f : R → T) (hf : f 0 = 0) :
    x.vary (fun s => (M s).map f) = (x.vary M).map f := by
  ext; simp [vary, apply_ite f, hf]

lemma vary_subport (y : Port A B) (N : S → Matrix B B R) :
    (x.sub y).vary N = x.vary (fun s => y.infM (N s)) := by
  classical
  ext s t
  simp [vary, infM, sub_fiber, sub_get, ite_and]

lemma infM_subport (y : Port A B) (N : Matrix B B R) :
    (x.sub y).infM N = x.infM (y.infM N) :=
  x.vary_subport y _

lemma vary_diagonal [DecidableEq A] [DecidableEq S] (D : S → A → R) :
    x.vary (fun s => diagonal (D s)) = diagonal (fun s => D s (x.get s)) := by
  ext s t
  by_cases hf : x.Fiber s t
  · simp [vary, hf, diagonal_apply, show x.get s = x.get t ↔ s = t from
      ⟨hf.eq, congrArg x.get⟩]
  simp [vary, hf, diagonal_apply, show s ≠ t from by rintro rfl; exact hf (x.fiber_refl s)]

end

lemma vary_add [AddMonoid R] (M N : S → Matrix A A R) :
    x.vary (fun s => M s + N s) = x.vary M + x.vary N := by
  ext s t
  by_cases h : x.Fiber s t <;> simp [vary, h]

lemma vary_one [Zero R] [One R] [DecidableEq A] [DecidableEq S] :
    x.vary (fun _ => (1 : Matrix A A R)) = 1 :=
  x.vary_diagonal (fun _ _ => 1)

section

variable [Semiring R] [Fintype S] [Fintype A]

lemma vary_mulVec (M : S → Matrix A A R) (v : S → R) (s : S) :
    ((x.vary M) *ᵥ v) s = ∑ a, M s (x.get s) a * v (x.put s a) := by
  symm
  simp only [mulVec, dotProduct]
  refine Fintype.sum_of_injective _ (x.put_injective s) _ _ ?_ ?_
  · intro t ht
    rw [x.vary_of_not M (fun h => ht ⟨_,h⟩), zero_mul]
  · intro a; rw [vary_put]

lemma vary_mul (M N : S → Matrix A A R) (h : x.Free N) :
    x.vary (fun s => M s * N s) = x.vary M * x.vary N := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i; funext s
  rw [← mulVec_mulVec]
  simp only [vary_mulVec, h _ _, get_put, put_put, Matrix.mul_apply, Finset.sum_mul,
    mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma infM_mul (M N : Matrix A A R) :
    x.infM (M*N) = x.infM M * x.infM N :=
  x.vary_mul _ _ (free_const N)

/-- Bundled inflation by a constant matrix. -/
def infHom [DecidableEq S] [DecidableEq A] : Matrix A A R →+* Matrix S S R where
  toFun := x.infM
  map_one' := x.vary_one
  map_zero' := x.vary_zero
  map_add' _ _ := x.vary_add _ _
  map_mul' := x.infM_mul

variable [Fintype B] {x} {y : Port S B}

/--
Slide actions on orthogonal ports through one another. The hypothesis compares
products of entries at a compatible square of coordinates; useful also when
the second action depends on the first port's value.
-/
lemma Orth.slide (h : x.Orth y)
    (M M' : S → Matrix A A R) (N N' : S → Matrix B B R)
    (hc : ∀ s a b, M s (x.get s) a * N (x.put s a) (y.get s) b =
      N' s (y.get s) b * M' (y.put s b) (x.get s) a) :
    x.vary M * y.vary N = y.vary N' * x.vary M' := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i; funext s
  simp only [← mulVec_mulVec, vary_mulVec, Finset.mul_sum, h.free _ _, h.other _ _,
    ← mul_assoc, hc, h.put]
  rw [Finset.sum_comm]

end

section
variable [CommSemiring R] [Fintype S] [Fintype A] [Fintype B] {x} {y : Port S B}

lemma Orth.vary_comm (h : x.Orth y) {M : S → Matrix A A R} {N : S → Matrix B B R}
    (hM : y.Free M) (hN : x.Free N) :
    x.vary M * y.vary N = y.vary N * x.vary M := by
  apply h.slide
  intro s a b; rw [hN, hM, mul_comm]

lemma Orth.intertwine (h : x.Orth y) (P : Matrix A A R) (N N' : S → Matrix B B R)
    (hN : ∀ s a, P (x.get s) a ≠ 0 → N (x.put s a) = N' s) :
    x.infM P * y.vary N = y.vary N' * x.infM P := by
  unfold infM
  apply h.slide
  intro s a b
  by_cases he : P (x.get s) a = 0
  · rw [he, zero_mul, mul_zero]
  rw [hN _ _ he, mul_comm]

end

end OAI.NumberTheory.RankCircuits.Pas.Port
