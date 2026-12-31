module

public import OAI.NumberTheory.Langlands.MGL.BasicLemmas
public import OAI.NumberTheory.Langlands.Parabolic
import OAI.NumberTheory.Langlands.Decompose
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bruhat decomposition for GL over a field

Minimize the sum of indices of the lowest nonzero entries of all columns through right
unipotent action. Repeated indices would contradict minimality, so the resulting matrix
is upper triangular times a permutation.
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {K : Type} [Field K]

private lemma exists_col_pivot (g : MGL n K) (j : Fin n) :
    ∃ i, g.val i j ≠ 0 ∧ ∀ k, g.val k j ≠ 0 → k ≤ i := by
  classical
  let s := Finset.univ.filter fun i => g.val i j ≠ 0
  have hs : s.Nonempty := by
    simp only [s, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! h
    have : ((g⁻¹).val * g.val) j j = 0 := by simp [Matrix.mul_apply, h]
    rw [Units.inv_mul, Matrix.one_apply_eq] at this
    exact one_ne_zero this
  exact ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2,
    fun k hk => s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩

private lemma exists_injective_pivot (g : MGL n K) :
    ∃ v ∈ unip n K, ∃ w : Equiv.Perm (Fin n),
      ∀ i j, w j < i → (g * v).val i j = 0 := by
  classical
  choose p hp hp' using exists_col_pivot (n := n) (K := K)
  let d (x : MGL n K) := ∑ j, (p x j).val
  have hex : ∃ m, ∃ v ∈ unip n K, d (g * v) = m :=
    ⟨_, 1, (unip n K).one_mem, rfl⟩
  obtain ⟨v,hv,he⟩ := Nat.find_spec hex
  let x := g * v
  suffices hi : Function.Injective (p x) by
    refine ⟨v, hv, Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),
      fun i j h => ?_⟩
    exact of_not_not fun hn => h.not_ge (hp' x j i hn)
  suffices hj : ∀ j k, j < k → p x j ≠ p x k by
    intro j k h
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact (hj _ _ hjk h).elim
    · rfl
    · exact (hj _ _ hkj h.symm).elim
  intro j k hjk heq
  -- Clear the pivot entry in column k by column j
  let c := -x.val (p x k) k / x.val (p x k) j
  let y := x * root hjk.ne c
  have hmin : d x ≤ d y := by
    change d (g * v) ≤ d (g * v * _)
    rw [he, mul_assoc]
    exact Nat.find_min' hex ⟨_, (unip n K).mul_mem hv (root_mem_unip hjk c), rfl⟩
  have hlt : p y k < p x k := by
    have h := hp y k
    have aux i : y.val i k = x.val i k + c * x.val i j := by
      simp [y, Matrix.mul_transvection_apply_same]
    by_contra! hi
    apply h
    rw [aux]
    rcases hi.lt_or_eq with hi|hi
    · have h₁ : x.val (p y k) k = 0 :=
        of_not_not fun h => hi.not_ge (hp' _ _ _ h)
      rw [← heq] at hi
      have h₂ : x.val (p y k) j = 0 :=
        of_not_not fun h => hi.not_ge (hp' _ _ _ h)
      simp [h₁,h₂]
    · have hn : x.val (p x k) j ≠ 0 := heq ▸ hp x j
      rw [← hi, show c = _ from rfl, div_mul_cancel₀ _ hn, add_neg_cancel]
  apply hmin.not_gt
  refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ _, hlt⟩
  intro l _
  by_cases hl : l = k
  · subst l; exact hlt.le
  · refine hp' x l (p y l) ?_
    have hh : y.val (p y l) l = x.val (p y l) l :=
      Matrix.mul_transvection_apply_of_ne _ _ _ _ hl _ _
    rw [← hh]
    exact hp y l

/-- Bruhat decomposition, left Borel and right unipotent. -/
lemma bruhat_borel_unip (g : MGL n K) :
    ∃ b ∈ borel n K, ∃ w, ∃ u ∈ unip n K, g = b * weyl K w * u := by
  obtain ⟨v,hv,w,h⟩ := exists_injective_pivot g
  refine ⟨g * v * (weyl K w)⁻¹, ?_, w, v⁻¹, (unip n K).inv_mem hv,
    by rw [inv_mul_cancel_right, mul_inv_cancel_right]⟩
  refine mem_borel.mpr fun i j hij => ?_
  rw [← map_inv, mul_weyl_apply]
  exact h _ _ (by simpa)

/-- Bruhat decomposition, two-sided unipotent. -/
theorem bruhat (g : MGL n K) :
    ∃ u ∈ unip n K, ∃ w d, ∃ v ∈ unip n K, g = u * weyl K w * diag d * v := by
  obtain ⟨b,hb,w,v,hv,rfl⟩ := bruhat_borel_unip g
  obtain ⟨u,hu,a,rfl⟩ := exists_mul_diag hb
  refine ⟨u,hu,w,a ∘ w,v,hv,?_⟩
  rw [mul_assoc u (weyl K w), weyl_mul_diag, ← mul_assoc u]
  have : (a ∘ w) ∘ ⇑(w⁻¹) = a := by ext; simp
  rw [this]

section Uniqueness

variable {w w' : Equiv.Perm (Fin n)}

private lemma weyl_eq_aux {b c : MGL n K} (hb : b ∈ borel n K) (hc : c ∈ borel n K)
    (h : b * weyl K w = weyl K w' * c) : w = w' := by
  have hle (j : Fin n) : (w'⁻¹ * w) j ≤ j := by
    by_contra! hj
    exact (diagProj ⟨b,hb⟩ (w j)).ne_zero (by
      rw [val_diagProj, ← mul_weyl_apply, h, weyl_mul_apply]
      exact mem_borel.mp hc hj)
  ext j : 1
  suffices (w'⁻¹ * w) j = j by simpa using congrArg w' this
  by_contra hn
  refine (Equiv.sum_comp (w'⁻¹ * w) Fin.val).not_lt ?_
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, (hle j).lt_of_ne hn⟩

lemma bruhat_weyl_eq {b c b' c' : MGL n K}
    (hb : b ∈ borel n K) (hc : c ∈ borel n K)
    (hb' : b' ∈ borel n K) (hc' : c' ∈ borel n K)
    (h : b * weyl K w * c = b' * weyl K w' * c') :
    w = w' := by
  apply weyl_eq_aux ((borel n K).mul_mem ((borel n K).inv_mem hb') hb)
    ((borel n K).mul_mem hc' ((borel n K).inv_mem hc))
  rwa [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]

lemma bruhat_unique {u u' v v' : MGL n K} {d d' : Fin n → Kˣ}
    (hu : u ∈ unip n K) (hv : v ∈ unip n K)
    (hu' : u' ∈ unip n K) (hv' : v' ∈ unip n K)
    (h : u * weyl K w * diag d * v = u' * weyl K w' * diag d' * v') :
    w = w' ∧ d = d' := by
  obtain rfl : w = w' := bruhat_weyl_eq (unip_le_borel hu)
    ((borel n K).mul_mem (diag_mem_borel d) (unip_le_borel hv)) (unip_le_borel hu')
    ((borel n K).mul_mem (diag_mem_borel d') (unip_le_borel hv'))
    (by simpa only [mul_assoc] using h)
  have he : (u'⁻¹ * u) * weyl K w * diag d = weyl K w * (diag d' * (v' * v⁻¹)) := by
    rw [mul_assoc u'⁻¹, mul_assoc u'⁻¹, inv_mul_eq_iff_eq_mul]
    simp only [← mul_assoc]
    rwa [eq_mul_inv_iff_mul_eq]
  refine ⟨rfl, ?_⟩
  ext j
  have hEntry := congrArg (fun x => x.val (w j) j) he
  rw [mul_diag_apply, mul_weyl_apply, weyl_mul_apply, diag_mul_apply, show w⁻¹ (w j) = j by simp,
    diag_of_mem_unip ((unip n K).mul_mem ((unip n K).inv_mem hu') hu),
    diag_of_mem_unip ((unip n K).mul_mem hv' ((unip n K).inv_mem hv)), one_mul,
    mul_one] at hEntry
  exact hEntry

end Uniqueness

end OAI.NumberTheory.Langlands.MGL
