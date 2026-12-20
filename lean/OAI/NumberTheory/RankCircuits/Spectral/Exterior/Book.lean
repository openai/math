module

public import OAI.NumberTheory.RankCircuits.Spectral.Separate
public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Pencil

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι X : Type*} [Fintype ι] {T : Theta}
    {D E : Matrix ι ι ℤ} {z w : ι → Z} {x : X → ι → Z}

/-- Complete system of sections of class (D,z), sampled at points `x`. -/
def book (T : Theta) (x : X → ι → Z) (D : Matrix ι ι ℤ) (z : ι → Z) :=
  pull x (space T D z)

theorem mem_book {u} :
    u ∈ book T x D z ↔ ∃ f, Sec T D z f ∧ (fun i => f (x i)) = u := Iff.rfl

theorem mem_book_of {f} (hf : Sec T D z f) (x : X → ι → Z) :
    (fun i => f (x i)) ∈ book T x D z := mem_book.mpr ⟨_, hf, rfl⟩

theorem book_mul :
    book T x D z * book T x E w ≤ book T x (D+E) (z+w) := by
  unfold book
  rw [← map_mul]
  exact pull_mono _ space_mul

theorem one_le_book : 1 ≤ book T x 0 0 := by
  intro u h
  obtain ⟨c,rfl⟩ := Submodule.mem_one.mp h
  exact mem_book_of (sec_const c) _

theorem book_collect {J : Type*} {D : J → Matrix ι ι ℤ} {z : J → ι → Z}
    {U : J → Submodule ℂ (X → ℂ)} {s : Finset J}
    (h : ∀ j ∈ s, Below (U j) (book T x (D j) (z j))) :
    Below (∏ j ∈ s, U j) (book T x (∑ j ∈ s, D j) (∑ j ∈ s, z j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Finset.sum_empty]
    exact Below.of_le one_le_book
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((h j (by simp)).mul (ih (fun k hk => h k (by simp [hk])))).trans
      (Below.of_le book_mul)

theorem series_le_book {d : ℤ} {r : Z} {v : ι → ℤ} :
    series T d r (fun i => pair v (x i)) ≤
      book T x (d • vecMulVec v v) (tens v r) := by
  intro _ h
  obtain ⟨f,hf,rfl⟩ := mem_series.mp h
  exact mem_book_of (sec_pull v hf) _

theorem book_extend {p : Pencil T} {v : ι → ℤ} {u : X → ℂ}
    (read : p.Reads (fun i => pair v (x i)) u)
    (sym : D.IsSymm) (deep : Deep D 2 v) :
    Below (book T x ((2:ℤ) • vecMulVec v v + D) (tens v p.label + z))
      (cell u * book T x D z) := by
  refine Below.trans (Below.of_le ?_) (read.above.mul (Below.refl _))
  intro _ h
  obtain ⟨F,hF,rfl⟩ := mem_book.mp h
  obtain ⟨U,V,hU,hV,rfl⟩ :=
    pencil_trick p.den_sec p.num_sec p.cover (by decide) sym deep hF
  exact Submodule.add_mem _
    (Submodule.mul_mem_mul
      (mem_series_of p.den_sec (fun i => pair v (x i))) (mem_book_of hU x))
    (Submodule.mul_mem_mul
      (mem_series_of p.num_sec (fun i => pair v (x i))) (mem_book_of hV x))

section Diagonal

variable [DecidableEq ι] {d : ι → ℤ}

open Function

private def axis (a : ι) : ι → ℤ := Pi.single a 1

private theorem pair_axis (a : ι) (y : ι → Z) : pair (axis a) y = y a := by
  rw [pair, Finset.sum_eq_single a]
  · simp [axis]
  · intro b _ h; simp [axis, h]
  · simp

theorem Sec.slice {F} (hF : Sec T (diagonal d) z F) (a : ι) (y : ι → Z) :
    T.Sec (d a) (z a) (fun t => F (update y a t)) := by
  let y₀ := update y a 0
  have dv : diagonal d *ᵥ axis a = (d a) • axis a := by
    funext b
    by_cases h : b = a <;> simp [axis, h, mulVec_diagonal]
  have pp : pair (diagonal d *ᵥ axis a) y₀ = 0 := by
    rw [dv, pair_smul_left, pair_axis]
    simp [y₀]
  have h := hF (axis a) y₀
  rw [pp, pair_axis, add_zero, dv, smul_dotProduct] at h
  have norm : axis a ⬝ᵥ axis a = 1 := by simp [axis]
  rw [norm, smul_eq_mul, mul_one] at h
  refine h.congr fun t => ?_
  rw [cut, pp, phase.zero_left, mul_one]
  congr 1
  funext b
  by_cases hb : b = a <;> simp [axis, hb, y₀, tens]

theorem book_diagonal :
    book T x (diagonal d) z ≤ ∏ a, series T (d a) (z a) (fun i => x i a) := by
  intro _ h
  obtain ⟨F,hF,rfl⟩ := mem_book.mp h
  exact separate hF.slice x

theorem sec_diagonal {f : ι → Z → ℂ} (h : ∀ a, T.Sec (d a) (z a) (f a)) :
    Sec T (diagonal d) z (∏ a, fun y => f a (y a)) := by
  have p (a : ι) : Sec T ((d a) • vecMulVec (axis a) (axis a))
      (tens (axis a) (z a)) (fun y => f a (y a)) := by
    simpa only [pair_axis] using sec_pull (axis a) (h a)
  refine (Sec.prod (fun a _ => p a)).adjust ?_ ?_
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply]
    rw [Finset.sum_eq_single i]
    · by_cases e : j = i <;> simp [axis, e, Ne.symm]
    · intro a _ ha; simp [axis, Ne.symm ha]
    · simp
  · funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [tens, axis]
    · intro a _ ha; simp [tens, axis, Ne.symm ha]
    · simp

end Diagonal

theorem book_mono {k} (h : Sec T (E-D) (w-z) k)
    (n : ∀ i, k (x i) ≠ 0) : Below (book T x D z) (book T x E w) := by
  refine ⟨_, n, fun u hu => ?_⟩
  have := book_mul (Submodule.mul_mem_mul (mem_book_of h x) hu)
  rwa [sub_add_cancel, sub_add_cancel] at this

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
