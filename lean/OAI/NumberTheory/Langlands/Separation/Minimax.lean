module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Minimax for additive realizations

Given an additive set of cost vectors, it has an element with all entries
strictly negative provided for any probability vector there is an element
of strictly negative weighted cost. Convex separation plus rounding.
-/

public section

namespace OAI.NumberTheory.Langlands.Separation

open Set Filter

variable {I : Type*} [Fintype I]

private def Orth (I : Type*) := (Set.univ : Set I).pi (fun _ => Set.Iio (0 : ℝ))

omit [Fintype I] in
private theorem mem_orth {x : I → ℝ} : x ∈ Orth I ↔ ∀ i, x i < 0 := by
  simp [Orth, Set.mem_pi]

private theorem in_hull (S : Set (I → ℝ)) (h0 : 0 ∈ S)
    (ht : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ x ∈ S, ∑ i, w i * x i < 0) :
    ∃ x ∈ convexHull ℝ S, ∀ i, x i < 0 := by
  classical
  by_contra! hn
  have hd : Disjoint (Orth I) (convexHull ℝ S) := disjoint_left.mpr fun x hx hx' => by
    obtain ⟨i, hi⟩ := hn x hx'
    exact (mem_orth.mp hx i).not_ge hi
  obtain ⟨f, t, hf, hf'⟩ := geometric_hahn_banach_open
    (convex_pi fun _ _ => convex_Iio _)
    (isOpen_set_pi finite_univ (fun _ _ => isOpen_Iio)) (convex_convexHull ..) hd
  have hf'' (x : I → ℝ) (hx : ∀ i, x i ≤ 0) : f x ≤ t := by
    let a := fun ε : ℝ => f (x - ε • (1 : I → ℝ))
    have ha : Continuous a := f.continuous.comp (by fun_prop)
    have h : a 0 ≤ t := le_of_tendsto (ha.continuousWithinAt (s := Ici 0) |>.mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun ε hε => (hf _ (mem_orth.mpr fun i => by
        simpa using sub_neg.mpr ((hx i).trans_lt hε))).le)
    simpa [a] using h
  have hz : 0 = t := by
    simpa using le_antisymm (hf'' 0 (fun _ => le_rfl)) (hf' _ (subset_convexHull _ _ h0))
  subst t
  let w : I → ℝ := fun i => f (Pi.single i 1)
  have hw (i) : 0 ≤ w i := by
    simpa [w] using hf'' (-(Pi.single i 1)) (by intro j; by_cases hj : j = i <;> simp [hj])
  have he (x) : ∑ i, w i * x i = f x := by
    have hv : ∑ i, x i • Pi.single i (1 : ℝ) = x := by
      ext; simp [Finset.sum_apply, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, w] using congrArg f hv
  have hp : 0 < ∑ i, w i := by
    simpa [← he] using hf (-1) (mem_orth.mpr fun i => by simp)
  obtain ⟨x, hx, h⟩ := ht (fun i => (∑ j, w j)⁻¹ * w i)
    (fun i => mul_nonneg (inv_nonneg.mpr hp.le) (hw i)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ hp.ne'])
  simp only [mul_assoc, ← Finset.mul_sum, he] at h
  exact h.not_ge (mul_nonneg (inv_nonneg.mpr hp.le) (hf' _ (subset_convexHull _ _ hx)))

theorem additive_minimax [Nonempty I] (S : Set (I → ℝ)) (ha : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)
    (ht : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ x ∈ S, ∑ i, w i * x i < 0) :
    ∃ x ∈ S, ∀ i, x i < 0 := by
  let M : AddSubmonoid (I → ℝ) :=
    { carrier := insert 0 S
      zero_mem' := mem_insert _ _
      add_mem' := by
        rintro x y (rfl|hx) hy
        · simpa
        rcases hy with rfl|hy
        · exact Or.inr (by simpa)
        · exact Or.inr (ha _ hx _ hy) }
  obtain ⟨x,hx,hneg⟩ := in_hull (M : Set (I → ℝ)) M.zero_mem (fun w hw hw' => by
    obtain ⟨x,hx,hx'⟩ := ht w hw hw'
    exact ⟨x,Or.inr hx,hx'⟩)
  obtain ⟨J,_,p,z,hp,_,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let b := fun i => ∑ j, |z j i|
  obtain ⟨r,h0,hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ i, b i / -x i < r :=
    ((eventually_ge_atTop 0).and
      (eventually_all.mpr fun i => eventually_gt_atTop _)).exists
  let n := fun j => ⌈r * p j⌉₊
  let y := ∑ j, n j • z j
  have hm : y ∈ M := M.sum_mem fun j _ => M.nsmul_mem (hz j) _
  have hy (i) : y i < 0 := by
    suffices y i ≤ r * x i + b i by
      have hri := (div_lt_iff₀ (neg_pos.mpr (hneg i))).mp (hr i)
      linarith only [this, hri]
    rw [← he]
    unfold y b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ (n j : ℝ) - r * p j := sub_nonneg.mpr (Nat.le_ceil _)
    have h2 : (n j : ℝ) - r * p j ≤ 1 := by
      linarith only [show (n j : ℝ) < r * p j + 1 from Nat.ceil_lt_add_one (mul_nonneg h0 (hp j))]
    have h3 : ((n j : ℝ) - r * p j) * z j i ≤ |z j i| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h1).trans
        (mul_le_of_le_one_left (abs_nonneg _) h2)
    rw [nsmul_eq_mul]; linarith only [h3]
  refine ⟨y, ?_, hy⟩
  rcases hm with h|h
  · have := hy (Classical.ofNonempty : I)
    rw [h] at this
    exact False.elim (lt_irrefl (0 : ℝ) this)
  · exact h

end OAI.NumberTheory.Langlands.Separation
