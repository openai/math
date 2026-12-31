module

public import OAI.NumberTheory.Langlands.BandMeasure
public import OAI.NumberTheory.Langlands.StepProfile.FoldDefs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Folding step profiles

For positive period the sum over shifts (defining `fold`) is locally
finite. Also realize the fold on a fundamental domain of the first variable
as a step profile (`turn`) and compute its mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.StepProfile

variable {G ι : Type*} {L a s : ℝ}

lemma floor_turn_eq (hL : 0 < L) (i : ℤ) :
    ⌊(s - a) / L⌋ = i ↔ s ∈ Set.Ico (a + i * L) (a + L + i * L) := by
  rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL, Set.mem_Ico]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

variable (x y : StepProfile G)

/-- Turn indices covering the support. -/
def turnRange (L a : ℝ) : Finset ℤ :=
  Finset.Icc ⌊(x.support.left - a) / L⌋ ⌊(x.support.right - a) / L⌋

lemma mem_turnRange (hL : 0 < L) (a : ℝ) {g} (h : x s g ≠ 0) :
    ⌊(s - a) / L⌋ ∈ x.turnRange L a := by
  have hs := x.support.le_hull (x := (s,g)) h
  refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hs.1 _) hL.le
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hs.2.le _) hL.le

lemma zero_of_notMem_turnRange (hL : 0 < L) (hs : s ∈ Set.Ico a (a + L))
    {i : ℤ} (hi : i ∉ x.turnRange L a) (g : G) : x (s + i * L) g = 0 := by
  by_contra h
  have he : ⌊(s + i * L - a) / L⌋ = i :=
    (floor_turn_eq hL _).mpr ⟨add_le_add_left hs.1 _, add_lt_add_left hs.2 _⟩
  exact hi (he ▸ x.mem_turnRange hL a h)

lemma fold_summable (hL : 0 < L) (e : Equiv.Perm G) (s g) :
    Summable (fun i : ℤ => x (s + i * L) ((e ^ i) g)) :=
  summable_of_ne_finset_zero (fun _ hi =>
    x.zero_of_notMem_turnRange hL (Set.left_mem_Ico.mpr (lt_add_of_pos_right s hL)) hi _)

lemma fold_eq_sum (hL : 0 < L) (e : Equiv.Perm G) (hs : s ∈ Set.Ico a (a + L)) (g) :
    x.fold L e s g = ∑ i ∈ x.turnRange L a, x (s + i * L) ((e ^ i) g) :=
  tsum_eq_sum (fun _ hi => x.zero_of_notMem_turnRange hL hs hi _)

@[simp] lemma fold_zero (L) (e : Equiv.Perm G) (s g) :
    (0 : StepProfile G).fold L e s g = 0 := by simp [fold]

lemma fold_add (hL : 0 < L) (e : Equiv.Perm G) (s g) :
    (x + y).fold L e s g = x.fold L e s g + y.fold L e s g :=
  (x.fold_summable hL e s g).tsum_add (y.fold_summable hL e s g)

lemma fold_sum (S : Finset ι) (f : ι → StepProfile G) (hL : 0 < L) (e : Equiv.Perm G) (s g) :
    (∑ i ∈ S, f i).fold L e s g = ∑ i ∈ S, (f i).fold L e s g := by
  classical
  induction S using Finset.induction_on <;> simp [fold_add _ _ hL, *]

lemma fold_scale (t L) (e : Equiv.Perm G) (s g) :
    (x.scale t).fold L e s g = max t 0 * x.fold L e s g := by
  simp [fold, tsum_mul_left]

lemma fold_nonneg (L) (e : Equiv.Perm G) (s g) : 0 ≤ x.fold L e s g :=
  tsum_nonneg (fun _ => x.nonneg ..)

lemma fold_mono {x y : StepProfile G} (hL : 0 < L) (h : x ≤ y) (e : Equiv.Perm G) (s g) :
    x.fold L e s g ≤ y.fold L e s g :=
  (x.fold_summable hL e s g).tsum_le_tsum (fun _ => h _ _) (y.fold_summable hL e s g)

lemma le_fold (hL : 0 < L) (e : Equiv.Perm G) (s g) : x s g ≤ x.fold L e s g := by
  simpa [fold] using (x.fold_summable hL e s g).le_tsum 0 (fun _ _ => x.nonneg ..)

lemma fold_period (L) (e : Equiv.Perm G) (s g) (i : ℤ) :
    x.fold L e (s + i * L) ((e ^ i) g) = x.fold L e s g := by
  refine Eq.trans ?_ ((Equiv.addRight i).tsum_eq (fun j => x (s + j * L) ((e ^ j) g)))
  apply tsum_congr
  intro j
  change x (s + i * L + j * L) _ = x (s + ↑(j + i) * L) ((e ^ (j + i)) g)
  rw [zpow_add, Equiv.Perm.mul_apply, Int.cast_add, add_mul, add_assoc, add_comm (↑i * L)]

lemma fold_of_short (hL : 0 < L) (e : Equiv.Perm G)
    (h : x.support ≤ Band.Ico a (a + L)) (hs : s ∈ Set.Ico a (a + L)) (g) :
    x.fold L e s g = x s g := by
  rw [fold, tsum_eq_single 0]
  · simp
  · intro i hi
    by_contra hne
    have h0 : s + (0:ℤ) • L ∈ Set.Ico a (a + L) := by simpa
    exact hi ((existsUnique_add_zsmul_mem_Ico hL s a).unique
      (by rw [zsmul_eq_mul]; exact h (x := (_, _)) hne) h0)

lemma fold_le_of_short {b} (hL : 0 < L) (e : Equiv.Perm G)
    (h : x.support ≤ Band.Ico a (a + L)) (hb : ∀ s g, x s g ≤ b)
    (s g) : x.fold L e s g ≤ b := by
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hL s a).exists
  rw [zsmul_eq_mul] at hi
  rw [← x.fold_period L e s g i, x.fold_of_short hL e h hi]
  apply hb

/-- Restrict the input to one turn. -/
def slice (L a : ℝ) (i : ℤ) : StepProfile G :=
  x.restrict (Band.Ico (a + i * L) (a + L + i * L))

lemma slice_apply (hL : 0 < L) (a : ℝ) (i : ℤ) (s g) :
    x.slice L a i s g = if ⌊(s - a) / L⌋ = i then x s g else 0 := by
  classical
  simp [slice, floor_turn_eq hL]

lemma sum_slice (hL : 0 < L) (a : ℝ) : ∑ i ∈ x.turnRange L a, x.slice L a i = x := by
  ext s g
  simp [slice_apply _ hL]
  exact fun h => by_contradiction (fun hne => h (x.mem_turnRange hL a (Ne.symm hne)))

/-- Restrict the fold to slopes in `[a,a+L)`. -/
def turn (L : ℝ) (e : Equiv.Perm G) (a : ℝ) : StepProfile G :=
  ∑ i ∈ x.turnRange L a, (x.slice L a i).shift (-(i * L)) (e ^ i).symm

lemma mass_turn [Finite G] (hL : 0 < L) (e : Equiv.Perm G) (a : ℝ) :
    (x.turn L e a).mass = x.mass := by
  simp only [turn, mass_sum, mass_shift]
  rw [← mass_sum, x.sum_slice hL]

open Classical in
lemma turn_apply (hL : 0 < L) (e : Equiv.Perm G) (a : ℝ) (s g) :
    x.turn L e a s g = if s ∈ Set.Ico a (a + L) then x.fold L e s g else 0 := by
  by_cases hs : s ∈ Set.Ico a (a + L)
  · rw [ite_eq_left hs, x.fold_eq_sum hL e hs]
    simp [turn, slice, Set.mem_Ico, hs.1, hs.2]
  · rw [ite_eq_right hs]
    simp [turn, slice, Set.mem_Ico, show ¬ (a ≤ s ∧ s < a + L) from hs]

lemma support_turn (hL : 0 < L) (e : Equiv.Perm G) (a : ℝ) :
    (x.turn L e a).support ≤ Band.Ico a (a + L) := by
  rw [Band.le_iff]
  intro s g
  contrapose
  intro hs
  have h : s ∉ Set.Ico a (a + L) := hs
  rw [mem_support]
  simp only [x.turn_apply hL, ite_eq_right h, ne_eq, not_not]

lemma fold_turn (hL : 0 < L) (e : Equiv.Perm G) (a : ℝ) :
    (x.turn L e a).fold L e = x.fold L e := by
  ext s g
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hL s a).exists
  rw [zsmul_eq_mul] at hi
  rw [← (x.turn L e a).fold_period L e s g i,
    fold_of_short _ hL e (x.support_turn hL e a) hi,
    x.turn_apply hL, ite_eq_left hi, x.fold_period]

lemma finite_range_fold [Finite G] (hL : 0 < L) (e : Equiv.Perm G) :
    (Set.range (fun p : ℝ × G => x.fold L e p.1 p.2)).Finite := by
  apply (x.turn L e 0).finite_range.subset
  rintro _ ⟨⟨s,g⟩, rfl⟩
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hL s 0).exists
  rw [zsmul_eq_mul] at hi
  refine ⟨(s + i * L, (e ^ i) g), ?_⟩
  simp only [x.turn_apply hL, ite_eq_left hi, x.fold_period]

open MeasureTheory

lemma measurable_fold (L) (e : Equiv.Perm G) (g) : Measurable (fun s => x.fold L e s g) :=
  Measurable.tsum fun _ => (x.measurable _).comp (measurable_id.add_const _)

lemma turn_indicator (hL : 0 < L) (e : Equiv.Perm G) (a : ℝ) (g) :
    (Set.Ico a (a + L)).indicator (fun s => x.fold L e s g) =
      (fun s => x.turn L e a s g) := by
  ext
  simp [Set.indicator, x.turn_apply hL]

lemma integrableOn_fold (hL : 0 < L) (e : Equiv.Perm G) (a : ℝ) (g) :
    IntegrableOn (fun s => x.fold L e s g) (Set.Ico a (a + L)) := by
  rw [← integrable_indicator_iff measurableSet_Ico, x.turn_indicator hL]
  exact integrable _ _

lemma mass_fold [Finite G] (hL : 0 < L) (e : Equiv.Perm G) (a : ℝ) :
    (∑' g, ∫ s in Set.Ico a (a + L), x.fold L e s g) = x.mass := by
  refine Eq.trans ?_ (x.mass_turn hL e a)
  rw [mass]
  apply tsum_congr
  intro g
  rw [← integral_indicator measurableSet_Ico, x.turn_indicator hL]

lemma mass_eq_of_fold_eq [Finite G] (hL : 0 < L) (e : Equiv.Perm G)
    (he : x.fold L e = y.fold L e) : x.mass = y.mass := by
  rw [← x.mass_fold hL e 0, ← y.mass_fold hL e 0, he]

lemma fold_shift (L) (e : Equiv.Perm G) (t) (i : ℤ) (s g) :
    (x.shift t (e ^ i)).fold L e s g = x.fold L e (s - t) ((e ^ i).symm g) := by
  apply tsum_congr
  intro j
  simp only [shift_apply, add_sub_right_comm]
  have h (k) : (e ^ i).symm k = (e ^ (-i)) k := by rw [zpow_neg]; rfl
  rw [h, h, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
    add_comm (-i)]

lemma fold_shift_period (L) (e : Equiv.Perm G) (i : ℤ) :
    (x.shift (i * L) (e ^ i)).fold L e = x.fold L e := by
  ext s g
  rw [fold_shift, ← x.fold_period L e (s - i * L) _ i]
  simp

end OAI.NumberTheory.Langlands.StepProfile
