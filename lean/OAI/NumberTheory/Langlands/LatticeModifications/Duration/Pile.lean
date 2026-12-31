module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Profit

/-!
## Offers and their sums

Given finite tails `T i ≤ o`, the offer at width b is
`packet o (T i) b`. An array cost is the rank gain of the join.
This file is independent of how tails/programs are constructed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
variable {ι : Type*}

def pile (o : X) (a : Finset ι) (w : ι → X) : X :=
  a.fold (· ⊔ ·) o w

def choosePile (o : X) (a : Finset ι) (T : ι → X) (b : ι → ℝ) :=
  pile o a fun i => packet o (T i) (b i)

section
omit [Ranked X] [BT X]

lemma pile_empty (o : X) (w : ι → X) : pile o ∅ w = o := by simp [pile]

lemma pile_insert [DecidableEq ι] (o : X) {a : Finset ι} {i} (h : i ∉ a) (w : ι → X) :
    pile o (insert i a) w = w i ⊔ pile o a w := Finset.fold_insert h

lemma pile_le {o x : X} {w : ι → X} {a : Finset ι} :
    pile o a w ≤ x ↔ o ≤ x ∧ ∀ i ∈ a, w i ≤ x := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [pile_empty]
  | @insert i a h ih =>
    rw [pile_insert o h, sup_le_iff, ih, Finset.forall_mem_insert]
    exact and_left_comm

lemma le_pile (o : X) (a : Finset ι) (w : ι → X) : o ≤ pile o a w :=
  (pile_le.mp (le_refl (pile o a w))).1

lemma member_le_pile (o : X) (a : Finset ι) (w : ι → X) {i} (hi : i ∈ a) :
    w i ≤ pile o a w :=
  (pile_le.mp (le_refl (pile o a w))).2 _ hi

lemma pile_mono {a : Finset ι} {v w : ι → X} (o : X) (h : ∀ i ∈ a, v i ≤ w i) :
    pile o a v ≤ pile o a w :=
  pile_le.mpr ⟨le_pile .., fun i hi => (h i hi).trans (member_le_pile _ _ _ hi)⟩

lemma pile_map {Y : Type*} [Lattice Y] (f : X → Y) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (o : X) (a : Finset ι) (w : ι → X) :
    f (pile o a w) = pile (f o) a (f ∘ w) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [pile_empty, pile_empty]
  | @insert i a h ih => rw [pile_insert o h, pile_insert _ h, hf, ih]; rfl

end

lemma choosePile_le {o x : X} {a : Finset ι} {T : ι → X} {b : ι → ℝ} :
    choosePile o a T b ≤ x ↔ o ≤ x ∧ ∀ i ∈ a, shift (T i) (b i) ≤ x := by
  rw [choosePile, pile_le]
  exact and_congr_right fun ho => forall₂_congr fun _ _ =>
    sup_le_iff.trans (and_iff_left ho)

lemma choosePile_mix (o : X) (a : Finset ι) (T : ι → X) (b c : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    choosePile o a T (fun i => max (b i - u) (c i)) =
      shift (choosePile o a T b) (-u) ⊔ choosePile o a T c := by
  refine eq_of_forall_ge_iff fun x => ?_
  rw [sup_le_iff, shift_le_iff, neg_neg, choosePile_le, choosePile_le, choosePile_le]
  constructor
  · rintro ⟨ho, hw⟩
    refine ⟨⟨ho.trans (le_shift x hu), ?_⟩, ho,
      fun i hi => (shift_mono_right _ (le_max_right ..)).trans (hw i hi)⟩
    intro i hi
    rw [le_shift_iff, shift_shift, ← sub_eq_add_neg]
    exact (shift_mono_right _ (le_max_left ..)).trans (hw i hi)
  rintro ⟨⟨-, hb⟩, ho, hc⟩
  refine ⟨ho, fun i hi => ?_⟩
  rcases le_total (b i - u) (c i) with h|h
  · rw [max_eq_right h]
    exact hc i hi
  · specialize hb i hi
    rw [max_eq_left h]
    rwa [le_shift_iff, shift_shift, ← sub_eq_add_neg] at hb

lemma excess_mix (o : X) (a : Finset ι) (T : ι → X) (b c : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    gap (shift (choosePile o a T b) (-u)) (choosePile o a T c) =
      gap (choosePile o a T (fun i => max (b i - u) (c i))) o -
      gap (choosePile o a T c) o := by
  have e : o ≤ choosePile o a T c := le_pile ..
  rw [choosePile_mix _ _ _ _ _ hu, gap_sup, sup_eq_left.mpr e, add_sub_cancel_right]

omit [BT X] in
lemma gap_pile (o : X) (a : Finset ι) (v w : ι → X) :
    gap (pile o a v) (pile o a w) ≤ ∑ i ∈ a, gap (v i) (w i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [pile_empty]
  | @insert i a h ih =>
    rw [pile_insert o h, pile_insert o h, Finset.sum_insert h]
    exact le_trans (le_trans (le_add_of_nonneg_right (gap_nonneg ..)) (gap_sup_add_gap_inf ..))
      (add_le_add le_rfl ih)

/-- One side's contribution to a comparison with a common envelope. -/
structure Tab (o x y : X) (K : ℝ) : Prop where
  lower : o ≤ x
  upper : x ≤ y
  loss : gap y o - gap x o ≤ K

variable {o x y z : X} {K : ℝ}

section
omit [BT X]

lemma Tab.gap_le (h : Tab o x y K) (hz : z ≤ y) : gap z x ≤ K := by
  refine (gap_mono_left hz x).trans (le_trans (le_of_eq ?_) h.loss)
  rw [gap_eq, gap_eq, gap_eq, sup_eq_left.mpr h.upper,
    sup_eq_left.mpr h.lower, sup_eq_left.mpr (h.lower.trans h.upper)]
  ring

/-- Length bound from member comparisons, width-independent. -/
lemma pile_abs_le (o : X) (a : Finset ι) (v w : ι → X)
    {c : ι → ℝ} (h : ∀ i ∈ a, ∃ z, Tab o (v i) z (c i) ∧ Tab o (w i) z (c i)) :
    |gap (pile o a v) o - gap (pile o a w) o| ≤ ∑ i ∈ a, c i := by
  rw [abs_sub_le_iff]
  have b (x y : ι → X) (g : ∀ i ∈ a, gap (x i) (y i) ≤ (c i)) :
      gap (pile o a x) o - gap (pile o a y) o ≤ ∑ i ∈ a, c i :=
    (sub_le_iff_le_add.mpr (gap_triangle _ (pile o a y) o)).trans
      ((gap_pile ..).trans (Finset.sum_le_sum g))
  constructor
  · refine b v w fun i hi => ?_
    obtain ⟨z,x,y⟩ := h i hi
    exact y.gap_le x.upper
  · refine b w v fun i hi => ?_
    obtain ⟨z,x,y⟩ := h i hi
    exact x.gap_le y.upper

lemma Tab.of_bounds (m δ : ℝ) (hn : 0 ≤ δ)
    {h B : ℝ} (hn' : 0 ≤ B) (hw : h ≤ B) (l : o ≤ x) (g : x ≤ y)
    (lo : m * max h 0 ≤ gap x o) (hi : gap y o ≤ (m + δ) * max h 0) :
    Tab o x y (δ * B) :=
  ⟨l, g, by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (max_le hw hn') hn)
    rw [add_mul] at hi
    linarith⟩

end

lemma packet_nonpos (le : x ≤ o) {h : ℝ} (hn : h ≤ 0) : packet o x h = o :=
  sup_eq_right.mpr ((shift_le x hn).trans le)

lemma packet_both (hx : x ≤ o) {h H : ℝ} (hle : h ≤ H) :
    face x o * max h 0 ≤ gap (packet o x h) o ∧
    gap (packet o x h) o ≤ ceil x o H * max h 0 := by
  rcases le_total h 0 with hn|hn
  · rw [packet_nonpos hx hn, max_eq_right hn, gap_self]
    simp
  · rw [max_eq_left hn]
    exact packet_bounds hx hn hle

lemma packet_mono (h : ℝ) (hle : x ≤ y) : packet o x h ≤ packet o y h :=
  sup_le_sup_right (shift_mono_left _ hle) _

/-- Compare a finite packet from x against an ideal offer z using a
common envelope packet from y. -/
lemma entry {h B H m δ : ℝ} (hn : 0 ≤ δ) (hB : 0 ≤ B)
    (hw : h ≤ B) (hle : h ≤ H)
    (hxy : x ≤ y) (hy : y ≤ o)
    (hx : m ≤ face x o)
    (hceil : ceil y o H ≤ m + δ)
    (hz : o ≤ z) (hu : z ≤ packet o y h)
    (hcost : m * max h 0 ≤ gap z o) :
    ∃ v, Tab o (packet o x h) v (δ * B) ∧ Tab o z v (δ * B) := by
  have low := (mul_le_mul_of_nonneg_right hx (le_max_right h 0)).trans
    (packet_both (hxy.trans hy) hle).1
  have high := (packet_both hy hle).2.trans
    (mul_le_mul_of_nonneg_right hceil (le_max_right _ _))
  exact ⟨_, .of_bounds _ _ hn hB hw le_sup_right (packet_mono h hxy) low high,
    .of_bounds _ _ hn hB hw hz hu hcost high⟩

lemma choosePile_map {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
    (f : X → Y) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hs : ∀ x t, f (shift x t) = shift (f x) t)
    (o : X) (a : Finset ι) (T : ι → X) (b : ι → ℝ) :
    f (choosePile o a T b) = choosePile (f o) a (f ∘ T) b := by
  rw [choosePile, choosePile, pile_map _ hf]
  simp [Function.comp_def, packet, hf, hs]

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
