module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Seg

/-!
# Partitions and mass additivity

An elementary quadrature lemma for increasing functions reduces
additivity of masses (including exponential mass) to counting.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Seg

open Finset

private theorem quadAux (f : ℝ → ℝ) (hf : Monotone f) (s : Finset ℝ)
    (C : ℝ) (hc : ∀ x ∈ s, f x ≤ C) :
    ∃ w : ℝ → ℝ, 0 ≤ w ∧ ∀ x ∈ s, (∑ y ∈ s, if x ≤ y then w y else 0) = C - f x := by
  induction s using Finset.induction_on_max generalizing C with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert a s h ih =>
    obtain ⟨w, hw, eq⟩ := ih (f a) (fun x hx => hf (h x hx).le)
    let w' (x : ℝ) := if x = a then C - f a else w x
    refine ⟨w', ?_, ?_⟩
    · intro x
      unfold w'
      split
      · exact sub_nonneg.mpr (hc a (mem_insert_self ..))
      · exact hw x
    · intro x hx
      rw [sum_insert (fun ha => lt_irrefl a (h a ha)), show w' a = _ from ite_eq_left rfl]
      rcases mem_insert.mp hx with rfl | hx
      · rw [ite_eq_left le_rfl, sum_eq_zero, add_zero]
        exact fun y hy => ite_eq_right (h y hy).not_ge
      · rw [ite_eq_left (h x hx).le]
        have he : (∑ y ∈ s, if x ≤ y then w' y else 0) = f a - f x := by
          rw [← eq x hx]
          refine sum_congr rfl fun y hy => ?_
          simp [w', (h y hy).ne]
        rw [he, sub_add_sub_cancel]

public section

open Classical in
/-- On intervals with endpoints in `s`, there is an exact quadrature
rule on `s`, with nonnegative weights. -/
theorem quadrature {f : ℝ → ℝ} (hf : Monotone f) (s : Finset ℝ) :
    ∃ w : ℝ → ℝ, 0 ≤ w ∧
      ∀ I : Seg, I.Pos → I.lo ∈ s → I.hi ∈ s →
        f I.hi - f I.lo = ∑ x ∈ s, if x ∈ I then w x else 0 := by
  obtain ⟨C, hc⟩ := (s.finite_toSet.image f).bddAbove
  obtain ⟨w, hw, eq⟩ := quadAux f hf s C (fun x hx => hc ⟨x, hx, rfl⟩)
  refine ⟨w, hw, fun I hi hl hr => ?_⟩
  rw [show f I.hi - f I.lo = (C - f I.lo) - (C - f I.hi) by abel,
    ← eq _ hl, ← eq _ hr, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : I.hi ≤ x
  · rw [ite_eq_left h, ite_eq_left (hi.lt.le.trans h), sub_self, ite_eq_right]
    exact fun hx => h.not_gt hx.2
  · simp [h, mem, lt_of_not_ge h]

variable {I J : Seg} {ι κ : Type*}

/-- For a packing by subintervals the total weight does not exceed
the available weight; in case of coverage we have equality. -/
theorem sum_increments {f : ℝ → ℝ} (hf : Monotone f)
    (hi : I.Pos) (s : Finset ι) (J : ι → Seg)
    (hpos : ∀ i ∈ s, (J i).Pos) (hle : ∀ i ∈ s, J i ≤ I)
    (hu : ∀ i ∈ s, ∀ j ∈ s, (J i).Hit (J j) → i = j) :
    (∑ i ∈ s, (f (J i).hi - f (J i).lo)) ≤ f I.hi - f I.lo ∧
    ((∀ x ∈ I, ∃ i ∈ s, x ∈ J i) →
      (∑ i ∈ s, (f (J i).hi - f (J i).lo)) = f I.hi - f I.lo) := by
  classical
  let t := I.endpoints ∪ s.biUnion fun i => (J i).endpoints
  obtain ⟨w, hw, quad⟩ := quadrature hf t
  have eq : (∑ i ∈ s, (f (J i).hi - f (J i).lo)) =
      ∑ x ∈ t, if ∃ i ∈ s, x ∈ J i then w x else 0 := by
    calc
      _ = ∑ i ∈ s, ∑ x ∈ t, if x ∈ J i then w x else 0 := by
        refine sum_congr rfl fun i hi => quad (J i) (hpos i hi) ?_ ?_
        · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, (J i).lo_endpoint⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, (J i).hi_endpoint⟩)
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        split
        · rename_i hx
          rcases hx with ⟨i, hi, hx⟩
          rw [sum_eq_single_of_mem i hi, ite_eq_left hx]
          exact fun j hj hne => ite_eq_right fun hy => hne (hu j hj i hi ⟨x, hy, hx⟩)
        · rename_i hx
          exact sum_eq_zero fun i hi => ite_eq_right fun hy => hx ⟨i, hi, hy⟩
  rw [eq, quad I hi (mem_union_left _ I.lo_endpoint) (mem_union_left _ I.hi_endpoint)]
  have sub {x : ℝ} : (∃ i ∈ s, x ∈ J i) → x ∈ I := by
    rintro ⟨i, hi, hx⟩
    exact mem_mono (hle i hi) hx
  constructor
  · refine sum_le_sum fun x _ => ?_
    split
    · next hx => exact le_of_eq (ite_eq_left (sub hx)).symm
    · exact ite_nonneg (hw x) le_rfl
  · intro cover
    exact sum_congr rfl fun x _ => if_congr ⟨sub, cover x⟩ rfl rfl

namespace Partition

variable {cell : ι → Seg}
variable (h : I.Partition cell)
include h

theorem existsUnique {x} (hx : x ∈ I) : ∃! i, x ∈ cell i :=
  let ⟨i, hi⟩ := h.cover hx
  ⟨i, hi, fun _ hj => h.unique ⟨x, hj, hi⟩⟩

theorem nonempty (hi : I.Pos) : Nonempty ι := (h.cover hi.lo_mem).nonempty

theorem mem_iff {x} : x ∈ I ↔ ∃ i, x ∈ cell i :=
  ⟨fun hx => h.cover hx, by
    rintro ⟨i, hi⟩
    exact mem_mono (h.le i) hi⟩

theorem inj_lo : Function.Injective fun i => (cell i).lo :=
  fun i j (he : (cell i).lo = (cell j).lo) =>
    h.unique ⟨_, (h.pos i).lo_mem, he ▸ (h.pos _).lo_mem⟩

theorem clear (i j : ι) {x} (hx : x ∈ (cell j).endpoints) : (cell i).Clear x := by
  by_cases g : (cell i).Hit (cell j)
  · obtain rfl := h.unique g
    exact clear_endpoint hx
  · exact (h.pos i).clear_of_not_hit (h.pos j) g hx

theorem exists_hit (g : J.Hit I) : ∃ i, J.Hit (cell i) :=
  let ⟨x, hx, hx'⟩ := g
  let ⟨i, hi⟩ := h.cover hx'
  ⟨i, x, hx, hi⟩

theorem exists_le (g : J.Hit I)
    (hc : ∀ i, ∀ x ∈ (cell i).endpoints, J.Clear x) : ∃ i, J ≤ cell i :=
  let ⟨i, gi⟩ := h.exists_hit g
  ⟨i, gi.le_of_clear (hc i)⟩

theorem shift (t : ℝ) : (I.shift t).Partition (fun i => (cell i).shift t) where
  pos i := (h.pos i).shift t
  le i := shift_le_shift.mpr (h.le i)
  cover hx :=
    let ⟨_, hi⟩ := h.cover (mem_shift.mp hx)
    ⟨_, mem_shift.mpr hi⟩
  unique hij := h.unique (shift_hit_shift.mp hij)

theorem sum {f : ℝ → ℝ} (hf : Monotone f) [Fintype ι] (hi : I.Pos) :
    ∑ i, (f (cell i).hi - f (cell i).lo) = f I.hi - f I.lo :=
  (sum_increments hf hi univ cell
    (fun i _ => h.pos i) (fun i _ => h.le i) (fun _ _ _ _ hij => h.unique hij)).2 fun _ hx =>
      let ⟨i, hi⟩ := h.cover hx
      ⟨i, mem_univ _, hi⟩

theorem sum_span [Fintype ι] (hi : I.Pos) :
    ∑ i, (cell i).span = I.span :=
  h.sum monotone_id hi

theorem sum_cost [Fintype ι] (hi : I.Pos) :
    ∑ i, (cell i).cost = I.cost :=
  h.sum Real.exp_monotone hi

variable {coarse : κ → Seg} (u : I.Partition coarse)
include u

/-- Refining one partition by another. -/
theorem cover_fiber (p : ι → κ) (hp : ∀ i, cell i ≤ coarse (p i)) {x k}
    (hx : x ∈ coarse k) : ∃ i, p i = k ∧ x ∈ cell i :=
  let ⟨i, hi⟩ := h.cover (mem_mono (u.le k) hx)
  ⟨i, u.unique ⟨x, mem_mono (hp i) hi, hx⟩, hi⟩

theorem fiber (p : ι → κ) (hp : ∀ i, cell i ≤ coarse (p i)) (k : κ) :
    (coarse k).Partition (fun i : {i // p i = k} => cell i) where
  pos i := h.pos i
  le i := (hp i).trans (le_of_eq (congrArg coarse i.2))
  cover hx :=
    let ⟨i, hi, g⟩ := h.cover_fiber u p hp hx
    ⟨⟨i, hi⟩, g⟩
  unique hij := Subtype.ext (h.unique hij)

theorem refine_of_clear
    (hc : ∀ i k, ∀ x ∈ (coarse k).endpoints, (cell i).Clear x) :
    ∃ p : ι → κ, ∀ i, cell i ≤ coarse (p i) :=
  Classical.axiomOfChoice fun i => u.exists_le ((h.pos i).hit.mono le_rfl (h.le i)) (hc i)

end Partition

/-! ### Canonical subdivision -/

theorem mem_cells {cuts : Finset ℝ} : J ∈ I.cells cuts ↔
    J.lo ∈ I.endpoints ∪ cuts ∧ J.hi ∈ I.endpoints ∪ cuts ∧
      J.Pos ∧ J ≤ I ∧ ∀ s ∈ cuts, J.Clear s := by
  cases J
  simp [cells, and_assoc]

theorem cells_clear {cuts : Finset ℝ} (h : J ∈ I.cells cuts)
    {x : ℝ} (hx : x ∈ I.endpoints ∪ cuts) : J.Clear x := by
  obtain ⟨-, -, -, hj, hc⟩ := mem_cells.mp h
  exact (mem_union.mp hx).elim (fun g => (clear_endpoint g).mono hj) (hc x)

theorem cells_unique {cuts : Finset ℝ} {K : Seg}
    (hj : J ∈ I.cells cuts) (hk : K ∈ I.cells cuts) (h : J.Hit K) : J = K := by
  have ends {L : Seg} (g : L ∈ I.cells cuts) : L.endpoints ⊆ I.endpoints ∪ cuts := by
    intro x hx
    rcases mem_endpoints.mp hx with rfl | rfl
    · exact (mem_cells.mp g).1
    · exact (mem_cells.mp g).2.1
  exact le_antisymm
    (h.le_of_clear (fun _ hx => cells_clear hj (ends hk hx)))
    (h.symm.le_of_clear (fun _ hx => cells_clear hk (ends hj hx)))

theorem cells_cover (cuts : Finset ℝ) {x : ℝ} (hx : x ∈ I) :
    ∃ J ∈ I.cells cuts, x ∈ J := by
  let ls := (I.endpoints ∪ cuts).filter (· ≤ x)
  let rs := (I.endpoints ∪ cuts).filter (x < ·)
  have hl : I.lo ∈ ls := mem_filter.mpr ⟨mem_union_left _ I.lo_endpoint, hx.1⟩
  have hr : I.hi ∈ rs := mem_filter.mpr ⟨mem_union_left _ I.hi_endpoint, hx.2⟩
  obtain ⟨l, hl', hlmax⟩ := exists_max_image ls id ⟨_, hl⟩
  obtain ⟨r, hr', hrmin⟩ := exists_min_image rs id ⟨_, hr⟩
  obtain ⟨hlmem, hlx⟩ := mem_filter.mp hl'
  obtain ⟨hrmem, hrx⟩ := mem_filter.mp hr'
  refine ⟨⟨l, r⟩, mem_cells.mpr ⟨hlmem, hrmem, hlx.trans_lt hrx,
    ⟨hlmax _ hl, hrmin _ hr⟩, ?_⟩, hlx, hrx⟩
  intro s hs
  rcases le_or_gt s x with hsx | hsx
  · exact Or.inl (hlmax s (mem_filter.mpr ⟨mem_union_right _ hs, hsx⟩))
  · exact Or.inr (hrmin s (mem_filter.mpr ⟨mem_union_right _ hs, hsx⟩))

theorem partition_cells (I : Seg) (cuts : Finset ℝ) :
    I.Partition (fun J : ↥(I.cells cuts) => J) where
  pos J := (mem_cells.mp J.2).2.2.1
  le J := (mem_cells.mp J.2).2.2.2.1
  cover hx :=
    let ⟨J, hj, g⟩ := cells_cover cuts hx
    ⟨⟨J, hj⟩, g⟩
  unique {J K} h := Subtype.ext (cells_unique J.2 K.2 h)

theorem card_cells (I : Seg) (cuts : Finset ℝ) :
    (I.cells cuts).card ≤ cuts.card + 1 := by
  calc
    _ ≤ (insert I.lo cuts).card := by
      apply card_le_card_of_injOn lo
      · intro J h
        obtain ⟨g, -, pos, le, -⟩ := mem_cells.mp h
        apply mem_insert.mpr
        rcases mem_union.mp g with h | h
        · exact Or.inl ((mem_endpoints.mp h).resolve_right (pos.lt.trans_le le.2).ne)
        · exact Or.inr h
      · intro J h K g e
        exact congrArg Subtype.val ((I.partition_cells cuts).inj_lo (a₁ := ⟨J, h⟩) (a₂ := ⟨K, g⟩) e)
    _ ≤ _ := card_insert_le ..

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Seg
