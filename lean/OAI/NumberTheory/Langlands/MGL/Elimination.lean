module

public import OAI.NumberTheory.Langlands.MGL.Congruence
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Nonarchimedean elimination

We clear rows from the bottom up. Choosing a maximal pivot ensures the required column
operations lie in the maximal compact. Variants give:

* one-sided triangularization (Iwasawa)
* two-sided diagonalization (Cartan)
* triangularization by a lower unipotent in a given principal congruence subgroup
  (Iwahori factorization).

See `LocalIwasawa`, `Cartan`, `Blocks.Iwahori` for the resulting decompositions.
-/

public section

noncomputable section

open Matrix

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ}

private lemma descend {X : Type} (x : X) (P : Fin n → X → Prop)
    (step : ∀ i y, (∀ j > i, P j y) → ∃ z, ∀ j ≥ i, P j z) :
    ∃ y, ∀ i, P i y := by
  have aux (m) (h : m ≤ n) : ∃ y, ∀ i, m ≤ i.val → P i y := by
    induction h using Nat.decreasingInduction with
    | self =>
      exact ⟨x, fun i h ↦ (i.isLt.not_ge h).elim⟩
    | of_succ k h ih =>
      obtain ⟨y, hy⟩ := ih
      exact step ⟨_, h⟩ y hy
  obtain ⟨y, hy⟩ := aux 0 (Nat.zero_le _)
  exact ⟨y, fun i ↦ hy i (Nat.zero_le _)⟩

variable {K : Type} [NontriviallyNormedField K]

private def Good (i : Fin n) (g : MGL n K) : Prop := ∀ j < i, g.val i j = 0


private lemma mul_w_apply (g : MGL n K) (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (g * weyl K w).val i j = g.val i (w j) := by simp [Matrix.mul_apply, weyl_apply]

private lemma Good.swap {i k j : Fin n} {g : MGL n K} (hg : Good j g)
    (h : i < j) (hk : k ≤ i) : Good j (g * weyl K (Equiv.swap i k)) := by
  intro l hl
  rw [mul_w_apply]
  apply hg
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

variable [LocalFld K] [IsUltrametricDist K]

lemma norm_diag_of_mem_congrK {m : ℕ} (hm : 0 < m) {g : MGL n K}
    (hg : g ∈ congrK n K m) (i : Fin n) :
    ‖g.val i i‖ = 1 := by
  have h : ‖g.val i i + -1‖ < 1 := by
    simpa [sub_eq_add_neg] using ((mem_congrK_norm.mp hg).2 i i).trans_lt
      (pow_lt_one₀ (norm_nonneg _) (norm_uniformizer_lt_one K) hm.ne')
  simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (h.trans_le (by simp))


private lemma clear_row {i : Fin n} {g : MGL n K} (hg : ∀ j > i, Good j g)
    (pivot : ∀ j < i, ‖g.val i j‖ ≤ ‖g.val i i‖) :
    ∃ b ∈ maxK n K,
      (∀ j ≥ i, Good j (g * b)) ∧
      (∀ j ≥ i, ∀ k, (g * b).val k j = g.val k j) ∧
      b.transpose ∈ unip n K ∧
      (∀ m : ℕ, 0 < m → g ∈ congrK n K m → b ∈ congrK n K m) := by
  let c := fun j ↦ if j < i then -g.val i j / g.val i i else 0
  let A : Matrix (Fin n) (Fin n) K := of fun k j ↦ if k = i then c j else 0
  have tri {k j} (h : k ≤ j) : (1 + A) k j = (1 : Matrix (Fin n) (Fin n) K) k j := by
    by_cases e : k = i
    · subst k; simp [A, c, h.not_gt]
    · simp [A, e]
  have hd : (1 + A).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [tri le_rfl]
    · intro k j (h : k < j)
      rw [tri h.le, Matrix.one_apply_ne h.ne]
  have hu : IsUnit (1 + A) := (Matrix.isUnit_iff_isUnit_det _).mpr (hd.symm ▸ isUnit_one)
  let b : MGL n K := hu.unit
  have hb : b ∈ maxK n K := by
    rw [mem_maxK_iff_det]
    change (∀ k j, ‖(1 + A) k j‖ ≤ 1) ∧ ‖(1 + A).det‖ = 1
    refine ⟨fun k j ↦ ?_, by simp [hd]⟩
    by_cases h : j < k
    · by_cases e : k = i
      · subst k
        simpa [A, h.ne', c, h] using div_le_one_of_le₀ (pivot j h) (norm_nonneg _)
      · simp [A, h.ne', e]
    · rw [tri (le_of_not_gt h), Matrix.one_apply]
      split <;> simp
  have hmul (k j) : (g * b).val k j = g.val k j + g.val k i * c j := by
    change (g.val * (1 + A)) k j = _
    rw [mul_add, mul_one]
    simp [Matrix.mul_apply, A]
  refine ⟨b, hb, ?_, ?_, ?_, ?_⟩
  · intro k hk j hj
    rw [hmul]
    rcases hk.eq_or_lt with rfl | h
    · rw [show c j = _ from ite_eq_left hj]
      by_cases hz : g.val i i = 0
      · rw [hz, zero_mul, add_zero]; simpa [hz] using pivot j hj
      · rw [mul_div_cancel₀ _ hz, add_neg_cancel]
    · rw [hg _ h _ hj, hg _ h _ h, zero_mul, zero_add]
  · intro j hj k; simp [hmul, c, hj.not_gt]
  · rw [mem_unip]
    intro j k h
    exact (tri h).trans (by simp [Matrix.one_apply, @eq_comm _ k j])
  · intro m hm hm'
    refine mem_congrK_norm.mpr ⟨hb, ?_⟩
    change ∀ k j, ‖(1 + A - 1) k j‖ ≤ _
    rw [add_sub_cancel_left]
    intro k j
    simp only [A, c, of_apply]
    split_ifs with _ h
    · simpa [norm_diag_of_mem_congrK hm hm', h.ne'] using (mem_congrK_norm.mp hm').2 i j
    all_goals rw [norm_zero]; positivity

lemma iwasawa_borel_ultra (g : MGL n K) :
    ∃ (b : borel n K) (k : maxK n K), g = b.val * k.val := by
  suffices ∃ k : maxK n K, ∀ j, Good j (g * k.val) by
    obtain ⟨k, hk⟩ := this
    exact ⟨⟨_, mem_borel.mpr hk⟩, k⁻¹, (mul_inv_cancel_right g k.val).symm⟩
  refine descend (1 : maxK n K) (fun i k ↦ Good i (g * k.val)) ?_
  intro i k hk
  obtain ⟨j, hj, hj'⟩ := (Finset.Iic i).exists_max_image (fun j ↦ ‖(g * k.val).val i j‖)
    ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  rw [Finset.mem_Iic] at hj
  let w := Equiv.swap i j
  have h (l : Fin n) (hl : i < l) := (hk l hl).swap hl hj
  obtain ⟨b, hb, hb', -⟩ := clear_row h (by
    intro l hl
    rw [mul_w_apply, mul_w_apply, Equiv.swap_apply_left]
    apply hj'
    rw [Finset.mem_Iic, Equiv.swap_apply_def]
    split_ifs <;> omega)
  refine ⟨⟨k.val * weyl K w * b, (maxK n K).mul_mem
    ((maxK n K).mul_mem k.prop (weyl_mem_maxK _)) hb⟩, ?_⟩
  simpa only [w, mul_assoc] using hb'

lemma iwahori_borel {m : ℕ} (hm : 0 < m) {g : MGL n K} (hg : g ∈ congrK n K m) :
    ∃ (b : borel n K) (v : unip n K),
      b.val ∈ congrK n K m ∧ v.val ∈ congrK n K m ∧ g = b.val * transpose v.val := by
  let H := congrK n K m ⊓ (Blocks.ones n).lowerUnipotent K
  suffices ∃ k : H, ∀ i, Good i (g * k.val) by
    obtain ⟨k, hk⟩ := this
    have h := H.inv_mem k.prop
    exact ⟨⟨_, mem_borel.mpr hk⟩, ⟨_, ((Blocks.ones n).mem_lowerUnipotent_iff_transpose).mp h.2⟩,
      (congrK n K m).mul_mem hg k.prop.1, transpose_mem_congrK h.1,
      (mul_inv_cancel_right g k.val).symm⟩
  refine descend (1 : H) (fun i k ↦ Good i (g * k.val)) ?_
  intro i k hk
  have hc := (congrK n K m).mul_mem hg k.prop.1
  obtain ⟨b, -, h, -, hu, hb⟩ := clear_row hk (fun j _ ↦
    (norm_le_one_of_mem_maxK (congrK_le_maxK hc) _ _).trans (norm_diag_of_mem_congrK hm hc i).ge)
  refine ⟨⟨k.val * b, H.mul_mem k.prop ⟨hb m hm hc,
    (Blocks.ones n).mem_lowerUnipotent_iff_transpose.mpr hu⟩⟩, ?_⟩
  simpa only [mul_assoc] using h


private def Both (i : Fin n) (g : MGL n K) := Good i g ∧ Good i g.transpose

omit [LocalFld K] [IsUltrametricDist K] in
private lemma Both.sw {i j k : Fin n} {g : MGL n K} (hg : Both j g)
    (h : i < j) (hk : k ≤ i) : Both j (g * weyl K (Equiv.swap i k)) := by
  refine ⟨hg.1.swap h hk, fun l hl ↦ ?_⟩
  rw [val_transpose, transpose_apply, mul_w_apply,
    Equiv.swap_apply_of_ne_of_ne h.ne' (lt_of_le_of_lt hk h).ne']
  exact hg.2 l hl

omit [LocalFld K] in
private lemma both_pivot {i : Fin n} {g : MGL n K} (hg : ∀ j > i, Both j g) :
    ∃ c ∈ maxK n K, ∃ b ∈ maxK n K, (∀ j > i, Both j (c * g * b)) ∧
      ∀ j ≤ i, ∀ k ≤ i, ‖(c * g * b).val j k‖ ≤ ‖(c * g * b).val i i‖ := by
  let S := Finset.Iic i
  obtain ⟨⟨j, k⟩, h, hp⟩ := (S ×ˢ S).exists_max_image (fun p ↦ ‖g.val p.1 p.2‖)
    ⟨(i,i), by simp [S]⟩
  simp only [S, Finset.mem_product, Finset.mem_Iic] at h hp
  let c := transpose (weyl K (Equiv.swap i j))
  have he : c * g = transpose (g.transpose * weyl K (Equiv.swap i j)) := by simp [c]
  refine ⟨c, transpose_mem_maxK_ultra (weyl_mem_maxK _), weyl K (Equiv.swap i k),
    weyl_mem_maxK _, ?_, ?_⟩
  · intro l hl
    refine Both.sw ?_ hl h.2
    rw [he]
    exact (Both.sw (g := g.transpose) (hg l hl).symm hl h.1).symm
  · intro j' hj' k' hk'
    simp only [mul_w_apply, he, val_transpose, transpose_apply, Equiv.swap_apply_left]
    apply hp (Equiv.swap i j j', Equiv.swap i k k')
    constructor <;> dsimp <;> rw [Equiv.swap_apply_def] <;> split_ifs <;> omega

private lemma clear_both {i : Fin n} {g : MGL n K} (hg : ∀ j > i, Both j g)
    (pivot : ∀ j ≤ i, ∀ k ≤ i, ‖g.val j k‖ ≤ ‖g.val i i‖) :
    ∃ c ∈ maxK n K, ∃ b ∈ maxK n K, ∀ j ≥ i, Both j (c * g * b) := by
  obtain ⟨b, hb, h, he, -⟩ := clear_row (fun j hj ↦ (hg j hj).1)
    (fun j hj ↦ pivot i le_rfl j hj.le)
  have h' (j) (hj : i < j) : Good j (transpose (g * b)) :=
    fun k hk ↦ (he j hj.le k).trans ((hg j hj).2 k hk)
  obtain ⟨c, hc, h'', he', -⟩ := clear_row h' (by
    intro j hj
    simp only [val_transpose, transpose_apply, he i le_rfl]
    exact pivot j hj.le i le_rfl)
  refine ⟨_, transpose_mem_maxK_ultra hc, b, hb, fun j hj ↦ ?_⟩
  rw [mul_assoc, ← transpose_transpose (g * b), ← transpose_mul]
  exact ⟨fun k hk ↦ (he' j hj k).trans (h j hj k hk), h'' j hj⟩

lemma exists_cartan_diag (g : MGL n K) :
    ∃ (k k' : maxK n K) (a : Fin n → Kˣ), g = k.val * diag a * k'.val := by
  let H := maxK n K
  let P := fun (i : Fin n) (p : H × H) ↦ Both i (p.1.val * g * p.2.val)
  obtain ⟨⟨k,k'⟩, h⟩ := descend (1, 1) P (by
    intro i p hp
    obtain ⟨c, hc, b, hb, h, pivot⟩ := both_pivot hp
    obtain ⟨c', hc', b', hb', h'⟩ := clear_both h pivot
    refine ⟨(⟨c' * c * p.1.val, H.mul_mem (H.mul_mem hc' hc) p.1.prop⟩,
      ⟨p.2.val * b * b', H.mul_mem (H.mul_mem p.2.prop hb) hb'⟩), ?_⟩
    simpa only [P, mul_assoc] using h')
  let b : borel n K := ⟨_, mem_borel.mpr fun i ↦ (h i).1⟩
  refine ⟨k⁻¹, k'⁻¹, diagProj b, ?_⟩
  have he : diag (diagProj b) = k.val * g * k'.val := by
    apply Units.ext
    ext i j
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact (diagonal_apply_ne _ hl.ne).trans ((h j).2 i hl).symm
    · rw [val_diag, diagonal_apply_eq, val_diagProj]
    · exact (diagonal_apply_ne _ hl.ne').trans ((h i).1 j hl).symm
  rw [he]
  simp [mul_assoc]

end OAI.NumberTheory.Langlands.MGL
