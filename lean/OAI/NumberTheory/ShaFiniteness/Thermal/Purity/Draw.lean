module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Core

/-!
## A purity lemma for interval posteriors

Colored mass is additive along cuts, expense is superadditive. We can
isolate an inexpensive interval with its posterior nearly pure in the
following sense: all subintervals have nearly the same colors in
proportion (absolute error scaled to the isolated interval's mass).

Choose an interval with almost least ratio of
(expense minus quadratic score) to mass. The deficit relative to
the optimal ratio, using *fixed* forecast colors, is itself an
expense on intervals. Thus little score can be lost against posterior
anywhere within our interval.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

structure Draw (L : Type*) (ι : Type*) [Lattice L] where
  color : ι → Seg L → ℝ
  nn (i I) : 0 ≤ color i I
  split (i) (I : Seg L) {x} (h : x ∈ I) : color i (I.left h) + color i (I.right h) = color i I

namespace Draw

variable {L : Type*} {ι : Type*} [Fintype ι] [Lattice L] (d : Draw L ι) (I : Seg L)

def mass := ∑ i, d.color i I

lemma mass_nn : 0 ≤ d.mass I := Finset.sum_nonneg fun _ _ => d.nn ..

lemma mass_split {x} (h : x ∈ I) :
    d.mass (I.left h) + d.mass (I.right h) = d.mass I := by
  simp only [mass, ← Finset.sum_add_distrib, d.split]

lemma budget : Budget d.mass := ⟨d.mass_nn, fun I _ h => (d.mass_split I h).le⟩

lemma color_le (i) : d.color i I ≤ d.mass I :=
  Finset.single_le_sum (fun i _ => d.nn i I) (Finset.mem_univ i)

def post (i) := d.color i I / d.mass I

lemma post_nn (i) : 0 ≤ d.post I i := div_nonneg (d.nn ..) (d.mass_nn I)

lemma post_mul (i) : d.post I i * d.mass I = d.color i I := by
  rcases (d.mass_nn I).eq_or_lt with h|h
  · rw [← h, mul_zero]; exact le_antisymm (d.nn ..) ((d.color_le I i).trans_eq h.symm)
  · exact div_mul_cancel₀ _ h.ne'

lemma post_sum (h : 0 < d.mass I) : ∑ i, d.post I i = 1 := by
  apply mul_right_cancel₀ h.ne'
  simp only [Finset.sum_mul, post_mul, one_mul]
  rfl

/-- Additive score at fixed colors. -/
def score (b : ι → ℝ) :=
  ∑ i, (2 * b i * d.color i I - b i^2 * d.mass I)

lemma score_split {x} (h : x ∈ I) (b) :
    d.score (I.left h) b + d.score (I.right h) b = d.score I b := by
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.mass_split I h, ← d.split i I h]
  ring

lemma score_le_mass (b) : d.score I b ≤ d.mass I := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_nonneg (sq_nonneg (1 - b i)) (d.nn i I)
  linear_combination h + b i^2 * d.color_le I i

def perfect := d.score I (d.post I)

lemma gap (b) :
    d.perfect I - d.score I b = ∑ i, (b i - d.post I i)^2 * d.mass I := by
  rw [perfect, score, score, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.post_mul I i]
  ring

lemma perfect_ge (b) : d.score I b ≤ d.perfect I := by
  rw [← sub_nonneg, d.gap]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (d.mass_nn I)

lemma perfect_nn : 0 ≤ d.perfect I := by simpa [score] using d.perfect_ge I 0

lemma perfect_le : d.perfect I ≤ d.mass I := d.score_le_mass ..

lemma gap_test (b) (i) (e) :
    2 * e * (b i * d.mass I - d.color i I) - e^2 * d.mass I ≤ d.perfect I - d.score I b := by
  rw [d.gap, ← d.post_mul I i]
  apply le_trans _ (Finset.single_le_sum (fun i _ => mul_nonneg (sq_nonneg (b i - d.post I i))
    (d.mass_nn I)) (Finset.mem_univ i))
  linear_combination mul_nonneg (sq_nonneg (b i - d.post I i - e)) (d.mass_nn I)

theorem isolate [BoundedOrder L] {cost} (h : Budget cost)
    (cheap : cost ⊤ ≤ 1) (total : d.mass ⊤ = 1)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I, 0 < d.mass I ∧ cost I ≤ 3 * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  let rat J := (cost J - d.perfect J) / d.mass J
  let s := rat '' {J | 0 < d.mass J}
  let c := sInf s
  have bd : BddBelow s := by
    use -1
    rintro _ ⟨J,hj,rfl⟩
    exact (le_div_iff₀ hj).mpr (by linarith [d.perfect_le J, h.nn J])
  have low J : c * d.mass J ≤ cost J - d.perfect J := by
    rcases (d.mass_nn J).eq_or_lt with g|g
    · rw [← g, mul_zero]; linarith [d.perfect_le J, h.nn J]
    · exact (le_div_iff₀ g).mp (csInf_le bd ⟨J,g,rfl⟩)
  have hi : c ≤ 1 := by
    have a := low ⊤
    rw [total, mul_one] at a
    linarith [d.perfect_nn ⊤]
  have ne : s.Nonempty := ⟨_,⊤,one_pos.trans_eq total.symm,rfl⟩
  obtain ⟨_,⟨I,hI,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne
    (show c < c + e^2 by simpa using pow_pos pos 2)
  change 0 < d.mass I at hI
  have m := ((div_lt_iff₀ hI).mp near).le
  refine ⟨I,hI,?_,?_⟩
  · have sq : e^2 ≤ 1 := pow_le_one₀ pos.le small
    linear_combination m + d.mass I * hi + d.mass I * sq + d.perfect_le I
  let slack J := cost J - d.score J (d.post I) - c * d.mass J
  have b : Budget slack := by
    constructor
    · intro J
      unfold slack
      linarith [low J, d.perfect_ge J (d.post I)]
    · intro J x hx
      unfold slack
      linear_combination h.split J hx - c * d.mass_split J hx - d.score_split J hx (d.post I)
  have t : slack I ≤ e^2 * d.mass I := by
    unfold slack
    change cost I - d.perfect I - _ ≤ _
    linear_combination m
  intro J sub i
  have v := (b.mono sub).trans t
  unfold slack at v
  apply le_of_mul_le_mul_left _ (mul_pos two_pos pos)
  linear_combination d.gap_test J (d.post I) i e + low J + v + e^2 * d.budget.mono sub

end Draw
end OAI.NumberTheory.ShaFiniteness.Thermal
