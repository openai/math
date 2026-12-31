module
public import Mathlib.Algebra.BigOperators.Ring.Finset

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Charging a family of triangles against tree energy

At level d, intercept y, we have a piece along a label i of the tree.
Pieces are constant up to branch points and an increment bound is known
for combinations of intercept and level increments. We change from
individually chosen edge widths (as in P8 F0) to widths additively determined
by the leaf widths, sufficient here. Total length of the join is bounded by
half an energy.

The proof charges each piece's rank against the corresponding increment of
energy at each step. At level t the width is total mass F through that level
and intercept increment is F times the level increment; charge per edge is
F²/2 times level increment.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open scoped Classical
open Finset

variable {I : Type} [Fintype I] {L : Type*} [CompleteLattice L] [Ranked L]



private lemma gaps (z : L) (S : Finset L) :
    gap (S.sup id) z ≤ ∑ x ∈ S, gap x z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx, sup_insert, id_eq]
    apply le_trans _ (add_le_add (gap_anti_right
      (show z ≤ S.sup id ⊔ z from le_sup_right) x) ih)
    rw [gap_eq, gap_eq, gap_eq, sup_assoc]
    linarith

/-- Marginal charge split among indices with identical resulting piece. -/
lemma marginal_le (x y : I → L) (b : I → ℝ)
    (h : ∀ i, gap (y i) (x i) ≤ ∑ j with y j = y i, b j) :
    rk (⨆ i, y i) - rk (⨆ i, x i) ≤ ∑ i, b i := by
  let s := univ.image y
  have inc i (_ : i ∈ (univ : Finset I)) : y i ∈ s := mem_image_of_mem _ (mem_univ i)
  refine calc
    _ ≤ gap (s.sup id) (⨆ i, x i) := ?_
    _ ≤ ∑ z ∈ s, gap z (⨆ i, x i) := gaps _ _
    _ ≤ _ := ?_
  · rw [gap_eq]
    gcongr
    apply rk_mono
    exact iSup_le fun i => (le_sup (f := id) (inc i (mem_univ _))).trans le_sup_left
  · rw [← sum_fiberwise_of_maps_to inc]
    apply sum_le_sum
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact (gap_anti_right (le_iSup x i) _).trans (h i)

/-- Nonnegative ultrametric similarity, diagonal included (a cap depth). -/
structure Cap (d : I → I → ℝ) : Prop where
  symm (i j) : d i j = d j i
  nonneg (i j) : 0 ≤ d i j
  ultra (i j k) : min (d i j) (d j k) ≤ d i k

namespace Cap

variable {d : I → I → ℝ}

omit [Fintype I] in
lemma diag (h : Cap d) (i j) : d i j ≤ d i i := by
  simpa [h.symm j i] using h.ultra i j i

omit [Fintype I] in
lemma through (h : Cap d) {i j t} (ht : t ≤ d i j) (k) :
    min t (d i k) = min t (d j k) := by
  rw [le_antisymm_iff]
  constructor
  · apply le_min (min_le_left ..)
    rw [h.symm] at ht
    exact (min_le_min ht le_rfl).trans (h.ultra j i k)
  · exact le_min (min_le_left ..)
      ((min_le_min ht le_rfl).trans (h.ultra i j k))

/-- Data x for the triangle charging estimate with cap on total width C and
length factor λ = `k`. -/
structure Moves (d : I → I → ℝ) (x : I → ℝ → ℝ → L) (C k : ℝ) : Prop where
  zero i : x i 0 0 = ⊥
  common i j {t y : ℝ} : 0 ≤ t → t ≤ d i j → 0 ≤ y → y ≤ t * C → x i t y = x j t y
  advance i {s t y F : ℝ} : 0 ≤ s → s < t → t ≤ d i i →
    0 ≤ y → y ≤ s * C → 0 ≤ F → F ≤ C →
    gap (x i t (y + (t-s) * F)) (x i s y) ≤ k / 2 * (t-s) * F^2

/-- Induction along a partition of [a,b]. Only require steps between consecutive
levels; partition collects internal levels from `vs`. -/
lemma partition_induction (vs : Finset ℝ) {a : ℝ} {P : ℝ → Prop} (base : P a)
    (step : ∀ s t, a ≤ s → s < t → (∀ v ∈ vs, v ≤ s ∨ t ≤ v) → P s → P t)
    {b : ℝ} (hab : a ≤ b) : P b := by
  let prev x := (insert a vs).filter (· < x)
  suffices ∀ n x, a ≤ x → (prev x).card ≤ n → P x from this _ b hab le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hat ht
    obtain rfl | hat := hat.eq_or_lt
    · exact base
    have ha : a ∈ prev t := mem_filter.mpr ⟨mem_insert_self .., hat⟩
    let s := (prev t).max' ⟨a, ha⟩
    have smem : s ∈ prev t := max'_mem _ _
    have has : a ≤ s := le_max' _ _ ha
    have hst : s < t := (mem_filter.mp smem).2
    apply step s t has hst
    · intro v hv
      rcases lt_or_ge v t with h|h
      · exact .inl (le_max' _ _ (mem_filter.mpr ⟨mem_insert_of_mem hv, h⟩))
      exact .inr h
    apply ih (prev s).card _ s has le_rfl
    refine (card_lt_card ?_).trans_le ht
    constructor
    · intro x hx
      obtain ⟨hx, hxs⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, hxs.trans hst⟩
    · exact fun h => (mem_filter.mp (h smem)).2.false

/-- Triangle energy bound. Apply to a fixed value of the common passive marker. -/
theorem charge [CutOK L] (hd : Cap d) {k C : ℝ} (hk : 0 ≤ k) {x : I → ℝ → ℝ → L}
    (hx : Moves d x C k) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hc : ∑ i, f i ≤ C) :
    rk (⨆ i, x i (d i i) (∑ j, d i j * f j)) ≤
      k / 2 * ∑ i, (∑ j, d i j * f j) * f i := by
  let y t i := ∑ j, min t (d i j) * f j
  have y0 t (ht : 0 ≤ t) i : 0 ≤ y t i :=
    sum_nonneg fun j _ => mul_nonneg (le_min ht (hd.nonneg ..)) (hf j)
  have yc t (ht : 0 ≤ t) i : y t i ≤ t * C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hc ht)
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (min_le_left ..) (hf j)
  let z t i := x i (min t (d i i)) (y t i)
  let vs := univ.image fun a : I × I => d a.1 a.2
  have hv i j : d i j ∈ vs := mem_image_of_mem _ (mem_univ (i,j))
  suffices ∀ t : ℝ, 0 ≤ t → rk (⨆ i, z t i) ≤ k / 2 * ∑ i, y t i * f i by
    let t := (insert 0 vs).max' ⟨0, mem_insert_self ..⟩
    have ht i j : min t (d i j) = d i j :=
      min_eq_right (le_max' _ _ (mem_insert_of_mem (hv i j)))
    simpa only [z,y,ht] using this t (le_max' _ _ (mem_insert_self ..))
  refine @partition_induction vs 0 _ ?_ ?_
  · have ym i j : min 0 (d i j) = 0 := min_eq_left (hd.nonneg ..)
    simp [z, y, ym, hx.zero]
  · intro s t hs hst hstep ih
    have ht := hs.trans hst.le
    have sub i : 0 ≤ y t i - y s i :=
      sub_nonneg.mpr (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (min_le_min hst.le le_rfl) (hf j))
    suffices rk (⨆ i, z t i) - rk (⨆ i, z s i) ≤
        ∑ i, k / 2 * ((y t i - y s i) * f i) by
      rw [← mul_sum] at this
      simp_rw [sub_mul, sum_sub_distrib] at this
      rw [mul_sub] at this
      linarith
    apply marginal_le
    intro i
    have nn j : 0 ≤ k / 2 * ((y t j - y s j) * f j) :=
      mul_nonneg (by positivity) (mul_nonneg (sub j) (hf j))
    rcases hstep _ (hv i i) with h|h
    · have yi : y t i = y s i := sum_congr rfl fun j _ => by
        rw [min_eq_right ((hd.diag i j).trans (h.trans hst.le)),
          min_eq_right ((hd.diag i j).trans h)]
      have zi : z t i = z s i := by
        simp only [z, yi, min_eq_right h, min_eq_right (h.trans hst.le)]
      rw [zi, gap_self]
      exact sum_nonneg fun j _ => nn j
    let S := univ.filter fun j => t ≤ d i j
    let F := ∑ j ∈ S, f j
    have f0 : 0 ≤ F := sum_nonneg fun j _ => hf j
    have fC : F ≤ C := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun j _ _ => hf j)).trans hc
    have inc : y t i = y s i + (t - s) * F := by
      unfold y F S
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      split
      next hj =>
        rw [min_eq_left hj, min_eq_left (hst.le.trans hj)]
        ring
      next hj =>
        have hh := (hstep _ (hv i j)).resolve_right hj
        rw [min_eq_right hh, min_eq_right (hh.trans hst.le), mul_zero, add_zero]
    have adv := hx.advance i hs hst h (y0 s hs i) (yc s hs i) f0 fC
    rw [← inc] at adv
    have adv' : gap (z t i) (z s i) ≤ k / 2 * (t-s) * F^2 := by
      simpa only [z,min_eq_left h,min_eq_left (hst.le.trans h)] using adv
    apply adv'.trans
    have same (u) (hu : u ≤ t) j (hj : j ∈ S) : y u j = y u i :=
      sum_congr rfl fun _ _ => by rw [hd.through (hu.trans (mem_filter.mp hj).2)]
    calc k / 2 * (t-s) * F^2 = (k/2 * (y t i - y s i)) * F := by rw [inc]; ring
      _ = ∑ j ∈ S, k / 2 * ((y t j - y s j) * f j) := by
        rw [show F = ∑ j ∈ S, f j from rfl, mul_sum]
        exact sum_congr rfl fun j hj => by rw [same _ le_rfl j hj, same _ hst.le j hj, mul_assoc]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => nn j)
        intro j hj
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have e : t ≤ d i j := (mem_filter.mp hj).2
        have hh : t ≤ d j j := (show t ≤ d j i from (hd.symm i j) ▸ e).trans (hd.diag j i)
        simp only [z,min_eq_left h,min_eq_left hh,same _ le_rfl j hj]
        exact (hx.common i j ht e (y0 t ht i) (yc t ht i)).symm

end Cap
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
