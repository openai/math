module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Seg.Partition

/-!
# Universal fine cuts, with counting

Elementary bookkeeping for finite sets of at most `exp B` elements
(`Count`). A universal cut set `grid R` gives segments as fine as
needed, and is convenient to use also in defining common meshes.
We also give `logs R` for logarithms of positive integers in the
relevant range.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset Real

/-- A finite set costs at most `B` in log count. -/
def Count {α : Type*} (s : Finset α) (B : ℝ) : Prop := ↑s.card ≤ exp B

namespace Count

variable {α β : Type*} {s t : Finset α} {B C D : ℝ}

theorem le (h : Count s B) : ↑s.card ≤ exp B := h

theorem mono (h : Count s B) (he : B ≤ C) : Count s C :=
  h.le.trans (exp_le_exp.mpr he)

theorem of_card_le {u : Finset β} (h : Count s B) (hc : u.card ≤ s.card) : Count u B :=
  (Nat.cast_le.mpr hc).trans h.le

theorem empty : Count (∅ : Finset α) B := by
  simpa only [Count, card_empty, Nat.cast_zero] using (exp_pos B).le

theorem singleton (x : α) : Count {x} 0 := by
  simp only [Count, card_singleton, Nat.cast_one, exp_zero, le_rfl]

theorem image [DecidableEq β] (h : Count s B) (f : α → β) : Count (s.image f) B :=
  h.of_card_le card_image_le

theorem product (h : Count s B) {u : Finset β} (g : Count u C) :
    Count (s ×ˢ u) (B + C) := by
  rw [Count, card_product, Nat.cast_mul, exp_add]
  exact mul_le_mul h g (Nat.cast_nonneg _) (exp_pos _).le

theorem biUnion [DecidableEq β] (h : Count s B) {f : α → Finset β}
    (g : ∀ i ∈ s, Count (f i) C) : Count (s.biUnion f) (B + C) := by
  rw [Count, exp_add]
  calc
    _ ≤ ((∑ i ∈ s, (f i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _i ∈ s, exp C := by
      rw [Nat.cast_sum]; exact sum_le_sum g
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem exp_add_le (h : B + 1 ≤ D) (g : C + 1 ≤ D) :
    exp B + exp C ≤ exp D := by
  calc
    _ ≤ exp (D - 1) + exp (D - 1) :=
      add_le_add (exp_le_exp.mpr (le_sub_iff_add_le.mpr h))
        (exp_le_exp.mpr (le_sub_iff_add_le.mpr g))
    _ ≤ exp D := by
      have hg := mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (D - 1)).le
      rwa [mul_add, mul_one, ← exp_add, sub_add_cancel] at hg

theorem union [DecidableEq α] (h : Count s B) (g : Count t C)
    (hb : B + 1 ≤ D) (hc : C + 1 ≤ D) : Count (s ∪ t) D := by
  calc
    ((s ∪ t).card : ℝ) ≤ ↑s.card + ↑t.card := by exact_mod_cast card_union_le s t
    _ ≤ _ := (add_le_add h.le g.le).trans (exp_add_le hb hc)

theorem insert [DecidableEq α] (h : Count s B) (hb : 0 ≤ B) (x : α) :
    Count (insert x s) (B + 1) := by
  rw [← singleton_union]
  exact (singleton x).union h (add_le_add_left hb _) le_rfl

theorem cells {cuts : Finset ℝ} (h : Count cuts B) (hb : 0 ≤ B) (I : Seg) :
    Count (I.cells cuts) (B + 1) := by
  calc
    ((I.cells cuts).card : ℝ) ≤ ↑cuts.card + 1 := by exact_mod_cast I.card_cells cuts
    _ ≤ exp B + exp B := add_le_add h (one_le_exp hb)
    _ ≤ _ := exp_add_le le_rfl le_rfl

theorem endpoints (I : Seg) : Count I.endpoints 1 := by
  have : (I.endpoints.card : ℝ) ≤ 1 + 1 := by exact_mod_cast I.card_endpoints
  exact this.trans (add_one_le_exp 1)

end Count

/-! ## Universal cut and log sets -/

/-- Integer range up to `exp B`. -/
def natRange (B : ℝ) : Finset ℕ := range (⌊exp B⌋₊ + 1)

theorem mem_natRange {B : ℝ} {n : ℕ} : n ∈ natRange B ↔ (n : ℝ) ≤ exp B := by
  rw [natRange, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (exp_pos _).le]

theorem count_natRange {B : ℝ} (hb : 0 ≤ B) : Count (natRange B) (B + 1) := by
  rw [Count, natRange, card_range, Nat.cast_add, Nat.cast_one]
  exact (add_le_add (Nat.floor_le (exp_pos _).le) (one_le_exp hb)).trans
    (Count.exp_add_le le_rfl le_rfl)

/-- All logarithms needed. -/
def logs (R : ℝ) : Finset ℝ := (natRange (2 * R)).image fun n : ℕ => log n

theorem mem_logs {R x : ℝ} (h : ∃ n : ℕ, exp x = n) (hx : x ≤ 2 * R) : x ∈ logs R := by
  obtain ⟨n, hn⟩ := h
  refine mem_image.mpr ⟨n, ?_, ?_⟩
  · rwa [mem_natRange, ← hn, exp_le_exp]
  · rw [← hn, log_exp]

theorem count_logs {R : ℝ} (hr : 1 ≤ R) : Count (logs R) (3 * R) :=
  ((count_natRange (show 0 ≤ 2 * R by linarith)).image _).mono (by linarith)

/-- Universal fine grid on `[-2R,2R]`. -/
def grid (R : ℝ) : Finset ℝ :=
  (natRange (7 * R)).image fun n : ℕ => n * exp (-4 * R) - 2 * R

theorem count_grid {R : ℝ} (hr : 1 ≤ R) : Count (grid R) (8 * R) :=
  ((count_natRange (show 0 ≤ 7 * R by linarith)).image _).mono (by linarith)

theorem grid_fine {R : ℝ} (hr : 1 ≤ R) {I : Seg}
    (lo : -(2 * R) ≤ I.lo) (hi : I.hi ≤ 2 * R)
    (hc : ∀ x ∈ grid R, I.Clear x) : I.span ≤ exp (-4 * R) := by
  by_contra! h
  let a := (I.lo + 2 * R) / exp (-4 * R)
  let n := ⌊a⌋₊ + 1
  have ha : 0 ≤ a := div_nonneg (by linarith only [lo]) (exp_pos _).le
  have h₁ : I.lo + 2 * R < n * exp (-4 * R) := by
    rw [← div_lt_iff₀ (exp_pos _), show (n : ℝ) = ⌊a⌋₊ + (1 : ℝ) by simp [n]]
    exact Nat.lt_floor_add_one a
  have h₂ : n * exp (-4 * R) < I.hi + 2 * R := by
    rw [show (n : ℝ) = ⌊a⌋₊ + (1 : ℝ) by simp [n], add_mul, one_mul]
    have hf := (le_div_iff₀ (exp_pos (-4 * R))).mp (Nat.floor_le ha)
    rw [Seg.span] at h
    linarith only [hf, h]
  have he : 4 * R ≤ exp (3 * R) := by
    calc
      _ ≤ (2 * R + 1) * (R + 1) := by nlinarith only [hr]
      _ ≤ exp (2 * R) * exp R := mul_le_mul (add_one_le_exp _) (add_one_le_exp _)
          (by linarith only [hr]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  have hn : n ∈ natRange (7 * R) := by
    rw [mem_natRange, ← mul_le_mul_iff_left₀ (exp_pos (-4 * R)), ← exp_add,
      show 7 * R + -4 * R = 3 * R by ring]
    linarith only [hi, h₂, he]
  rcases hc (n * exp (-4 * R) - 2 * R) (mem_image.mpr ⟨n, hn, rfl⟩) with hl|hg
  · linarith only [hl, h₁]
  · linarith only [hg, h₂]

/-! ## Mesh indices -/

namespace Seg

/-- Wrapper type for indexing cells of the canonical partition. -/
def Index (I : Seg) (cuts : Finset ℝ) : Type := ↥(I.cells cuts)

instance (I : Seg) (cuts : Finset ℝ) : Fintype (I.Index cuts) :=
  inferInstanceAs (Fintype ↥(I.cells cuts))

namespace Index

variable {I : Seg} {cuts : Finset ℝ}

def seg (i : I.Index cuts) : Seg := i.val

theorem card (I : Seg) (cuts : Finset ℝ) :
    Nat.card (I.Index cuts) = (I.cells cuts).card := by
  rw [Seg.Index, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem mem (i : I.Index cuts) : i.seg ∈ I.cells cuts := i.property

theorem partition (I : Seg) (cuts : Finset ℝ) :
    I.Partition (seg (cuts := cuts) (I := I)) := I.partition_cells cuts

theorem clear (i : I.Index cuts) {x : ℝ} (hx : x ∈ cuts) : i.seg.Clear x :=
  cells_clear i.mem (mem_union_right _ hx)

theorem ends (i : I.Index cuts) : i.seg.endpoints ⊆ I.endpoints ∪ cuts := by
  intro x hx
  obtain ⟨hl, hr, -⟩ := mem_cells.mp i.mem
  rcases mem_endpoints.mp hx with rfl | rfl
  · exact hl
  · exact hr

theorem fine (i : I.Index cuts) {R : ℝ} (hr : 1 ≤ R)
    (hc : grid R ⊆ cuts) (lo : -(2 * R) ≤ I.lo) (hi : I.hi ≤ 2 * R) :
    i.seg.span ≤ exp (-4 * R) :=
  let h := (partition I cuts).le i
  grid_fine hr (lo.trans h.1) (h.2.trans hi) (fun _ hx => i.clear (hc hx))

variable {base : Finset ℝ}

theorem exists_parent (i : I.Index cuts) (h : base ⊆ cuts) :
    ∃ j : I.Index base, i.seg ≤ j.seg := by
  refine (partition I base).exists_le
    (((partition I cuts).pos i).hit.mono le_rfl ((partition I cuts).le i)) ?_
  intro j x hx
  exact cells_clear i.mem (union_subset_union (Subset.refl _) h (j.ends hx))

def parent (i : I.Index cuts) (h : base ⊆ cuts) : I.Index base :=
  (i.exists_parent h).choose

theorem le_parent (i : I.Index cuts) (h : base ⊆ cuts) :
    i.seg ≤ (i.parent h).seg :=
  (i.exists_parent h).choose_spec

end Index
end Seg
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
