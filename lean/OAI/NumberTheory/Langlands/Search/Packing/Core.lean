module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

/-!
# Packing lemma for separated leaves

Each leaf has a finite set of queries, and an event in those real coordinates.
We say they are separated if, amongst any subset of at least two leaves, two events
are incompatible on just the coordinates common to that subset.

The packing lemma compares a budget to the total (possibly signed) mass of the
events. Hypothesis: for any finite transcript of coordinate threshold tests on the
leaf there is a budget bounding the corresponding mass of that entire cell.
Such budgets must agree across leaves admitting that transcript, be nonnegative,
and not increase in total when splitting by a new test.

Morally one can refine by threshold tests until only one leaf remains. The proof
uses compactness on pieces capturing the positive gains.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Packing
open MeasureTheory

@[expose] public section

abbrev View {Q : Type} (p : Finset Q) := p → ℝ

/-- Leaf events on finite query sets. -/
structure Leaves (ι Q : Type) where
  path : ι → Finset Q
  event : ∀ i, Set (View (path i))
  meas (i) : MeasurableSet (event i)

/-- Threshold tests, most recent first. `true` records ≥ threshold. -/
abbrev Log (Q : Type) := List (Q × ℝ × Bool)

variable {ι Q : Type} {p : Finset Q}

open Classical in
/-- Read a coordinate, defaulting to zero outside the view. -/
def get (x : View p) (q : Q) : ℝ := if h : q ∈ p then x ⟨q, h⟩ else 0

lemma get_eq (x : View p) {q : Q} (h : q ∈ p) : get x q = x ⟨q, h⟩ :=
  dite_eq_left h

lemma continuous_get (q : Q) : Continuous (fun x : View p => get x q) := by
  unfold get
  split
  · exact continuous_apply _
  · exact continuous_const

def Allowed (p : Finset Q) (t : Log Q) : Prop := ∀ e ∈ t, e.1 ∈ p

@[simp] lemma allowed_nil : Allowed p [] := by simp [Allowed]

lemma allowed_cons {t : Log Q} {e} :
    Allowed p (e :: t) ↔ e.1 ∈ p ∧ Allowed p t := by simp [Allowed]

def cell (p : Finset Q) (t : Log Q) : Set (View p) :=
  {x | ∀ e ∈ t, e.2.1 ≤ get x e.1 ↔ e.2.2 = true}

@[simp] lemma cell_nil : cell p [] = Set.univ := by simp [cell]

lemma cell_high (t : Log Q) (q r) :
    cell p ((q, r, true) :: t) = {x | r ≤ get x q} ∩ cell p t := by
  ext
  simp [cell]

lemma cell_low (t : Log Q) (q r) :
    cell p ((q, r, false) :: t) = {x | r ≤ get x q}ᶜ ∩ cell p t := by
  ext
  simp [cell]

lemma measurable_cell (t : Log Q) : MeasurableSet (cell p t) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    rcases e with ⟨q, r, b⟩
    have h : MeasurableSet {x : View p | r ≤ get x q} :=
      measurableSet_le measurable_const (continuous_get _).measurable
    cases b
    · rw [cell_low]
      exact h.compl.inter ih
    · rw [cell_high]
      exact h.inter ih

lemma cell_split (μ : Measure (View p)) [IsFiniteMeasure μ]
    (s : Set (View p)) (t : Log Q) (q r) :
    μ.real (cell p ((q, r, true) :: t) ∩ s) +
      μ.real (cell p ((q, r, false) :: t) ∩ s) = μ.real (cell p t ∩ s) := by
  rw [cell_high, cell_low, Set.inter_assoc, Set.inter_assoc, Set.inter_comm _ (_ ∩ s),
    Set.inter_comm _ (_ ∩ s)]
  exact measureReal_inter_add_sdiff (measurableSet_le measurable_const
    (continuous_get _).measurable)

def Leaves.Separated (L : Leaves ι Q) : Prop :=
  ∀ S : Set ι,
    (∀ i ∈ S, ∀ j ∈ S, ∃ x ∈ L.event i, ∃ y ∈ L.event j,
      ∀ q, (∀ k ∈ S, q ∈ L.path k) → get x q = get y q) →
    S.Subsingleton

/-- Packing hypotheses for two families of finite measures on the leaves. -/
structure Budget (L : Leaves ι Q) (A : Finset ι)
    (μ ν : ∀ i, Measure (View (L.path i))) (v : ℝ) where
  val : ι → Log Q → ℝ
  nn : 0 ≤ v
  root (i) : val i [] ≤ v
  nonneg (i t) : 0 ≤ val i t
  consistent {i j t} : i ∈ A → j ∈ A → Allowed (L.path i) t → Allowed (L.path j) t →
    val i t = val j t
  split (i t q r) :
    val i ((q, r, true) :: t) + val i ((q, r, false) :: t) ≤ val i t
  bound {i t} : Allowed (L.path i) t →
    (μ i).real (cell _ t) - (ν i).real (cell _ t) ≤ val i t

end

variable {ι Q : Type}

/-! Compact sets compatible to any finite threshold resolution have compatible points. -/

open Set

private lemma match_compact {p p' : Finset Q} {s : Set (View p)} {s' : Set (View p')}
    (hs : IsCompact s) (hs' : IsCompact s') (P : Q → Prop)
    (h : ∀ l : List (Q × ℝ), (∀ u ∈ l, P u.1) →
      ∃ x ∈ s, ∃ y ∈ s', ∀ u ∈ l, u.2 ≤ get x u.1 ↔ u.2 ≤ get y u.1) :
    ∃ x ∈ s, ∃ y ∈ s', ∀ q, P q → get x q = get y q := by
  classical
  let U (u : {q // P q} × ℝ) : Set (View p × View p') :=
    {z | get z.1 u.1 < u.2 ∧ u.2 < get z.2 u.1} ∪
      {z | get z.2 u.1 < u.2 ∧ u.2 < get z.1 u.1}
  have op (u : {q // P q} × ℝ) : IsOpen (U u) := by
    have c : Continuous (fun z : View p × View p' => get z.1 u.1) :=
      (continuous_get _).comp continuous_fst
    have d : Continuous (fun z : View p × View p' => get z.2 u.1) :=
      (continuous_get _).comp continuous_snd
    exact ((isOpen_lt c continuous_const).inter (isOpen_lt continuous_const d)).union
      ((isOpen_lt d continuous_const).inter (isOpen_lt continuous_const c))
  by_contra! hn
  have cover : s ×ˢ s' ⊆ ⋃ u, U u := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨q, hq, ne⟩ := hn x hx y hy
    rcases lt_or_gt_of_ne ne with e | e
    · obtain ⟨r, hr⟩ := exists_between e
      exact mem_iUnion.mpr ⟨(⟨q, hq⟩, r), Or.inl hr⟩
    · obtain ⟨r, hr⟩ := exists_between e
      exact mem_iUnion.mpr ⟨(⟨q, hq⟩, r), Or.inr hr⟩
  obtain ⟨t, ht⟩ := (hs.prod hs').elim_finite_subcover U op cover
  obtain ⟨x, hx, y, hy, e⟩ := h (t.toList.map (fun u => (u.1.val, u.2))) (by
    intro _ hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    exact v.1.property)
  obtain ⟨u, hu, hxy⟩ := mem_iUnion₂.mp (ht (a := (x, y)) ⟨hx, hy⟩)
  have eu := e _ (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
  rcases hxy with hxy | hxy
  · exact hxy.1.not_ge (eu.mpr hxy.2.le)
  · exact hxy.1.not_ge (eu.mp hxy.2.le)

namespace Budget

variable {L : Leaves ι Q} {A : Finset ι} {μ ν : ∀ i, Measure (View (L.path i))}
  [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
  {v : ℝ}

private lemma compact_bound (B : Budget L A μ ν v) (sep : L.Separated)
    (K D : ∀ i, Set (View (L.path i)))
    (ck : ∀ i, IsCompact (K i)) (cd : ∀ i, IsCompact (D i))
    (sk : ∀ i, K i ⊆ L.event i) (sd : ∀ i, D i ⊆ (L.event i)ᶜ) :
    ∑ i ∈ A, ((μ i).real (K i) - (ν i).real (D i)ᶜ) ≤ v := by
  classical
  let gain (i : ι) (t : Log Q) :=
    (μ i).real (cell _ t ∩ K i) - (ν i).real (cell _ t ∩ (D i)ᶜ)
  have gsplit (i t q r) :
      gain i ((q, r, true) :: t) + gain i ((q, r, false) :: t) = gain i t := by
    unfold gain
    rw [← add_sub_add_comm, cell_split, cell_split]
  suffices ∀ S : Finset ι, S ⊆ A → ∀ p ∈ S, ∀ t : Log Q,
      (∀ i ∈ S, Allowed (L.path i) t) → ∑ i ∈ S, gain i t ≤ B.val p t by
    rcases A.eq_empty_or_nonempty with e | ⟨p, hp⟩
    · rw [e, Finset.sum_empty]
      exact B.nn
    · simpa [gain] using (this A (by rfl) p hp [] (by simp)).trans (B.root p)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS p hp t₀ ht₀
    by_contra! init
    let bad (t : Log Q) := (∀ i ∈ S, Allowed (L.path i) t) ∧
      B.val p t < ∑ i ∈ S, gain i t
    -- Each leaf meets any bad cell on its positive compact piece;
    -- otherwise badness would descend to a smaller set.
    have pos {t} (hb : bad t) (i) (hi : i ∈ S) : (cell _ t ∩ K i).Nonempty := by
      by_contra hn
      have hn' : gain i t ≤ 0 := by
        unfold gain
        rw [not_nonempty_iff_eq_empty.mp hn, measureReal_empty]
        exact sub_nonpos.mpr measureReal_nonneg
      apply hb.2.not_ge
      rw [← Finset.sum_erase_add _ _ hi]
      refine (add_le_of_nonpos_right hn').trans ?_
      rcases (S.erase i).eq_empty_or_nonempty with e | ⟨j, hj⟩
      · rw [e, Finset.sum_empty]
        exact B.nonneg ..
      · have hj' := Finset.mem_of_mem_erase hj
        rw [B.consistent (hS hp) (hS hj') (hb.1 _ hp) (hb.1 _ hj')]
        exact ih _ (Finset.erase_ssubset hi) ((S.erase_subset i).trans hS) j hj t
          (fun _ hk => hb.1 _ (Finset.mem_of_mem_erase hk))
    -- We can refine by any finite list of common-coordinate thresholds.
    let common (q) := ∀ i ∈ S, q ∈ L.path i
    have freeze (l : List (Q × ℝ)) (hl : ∀ u ∈ l, common u.1) :
        ∃ t, bad t ∧ ∀ u ∈ l, ∃ b, (u.1, u.2, b) ∈ t := by
      induction l with
      | nil => exact ⟨t₀, ⟨ht₀, init⟩, by simp⟩
      | cons u l ihl =>
        obtain ⟨t, hb, hf⟩ := ihl (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))
        let step b := (u.1, u.2, b) :: t
        have flag : ∃ b, B.val p (step b) < ∑ i ∈ S, gain i (step b) := by
          by_contra! hn
          have e := (add_le_add (hn true) (hn false)).trans (B.split ..)
          unfold step at e
          rw [← Finset.sum_add_distrib] at e
          simp_rw [gsplit] at e
          exact hb.2.not_ge e
        obtain ⟨b, hstep⟩ := flag
        refine ⟨step b, ⟨fun i hi => allowed_cons.mpr
          ⟨hl u (by simp) i hi, hb.1 i hi⟩, hstep⟩, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨b, List.mem_cons_self⟩
        · obtain ⟨c, hc⟩ := hf v hv
          exact ⟨c, List.mem_cons_of_mem _ hc⟩
    -- Any second compact set also meeting all bad cells
    -- is compatible with the positive compact piece.
    have compat (i) (hi : i ∈ S) (j) (J : Set (View (L.path j))) (cj : IsCompact J)
        (meet : ∀ t, bad t → (cell _ t ∩ J).Nonempty) :
        ∃ x ∈ K i, ∃ y ∈ J, ∀ q, common q → get x q = get y q := by
      refine match_compact (ck i) cj _ (fun l hl => ?_)
      obtain ⟨t, hb, hf⟩ := freeze l hl
      obtain ⟨x, hx, hx'⟩ := pos hb i hi
      obtain ⟨y, hy, hy'⟩ := meet t hb
      refine ⟨x, hx', y, hy', fun u hu => ?_⟩
      obtain ⟨b, hm⟩ := hf u hu
      exact (hx _ hm).trans (hy _ hm).symm
    -- Hence there's a single leaf.
    have sub : (S : Set ι).Subsingleton := by
      apply sep
      intro i hi j hj
      obtain ⟨x, hx, y, hy, e⟩ := compat i hi j _ (ck j) (fun _ hb => pos hb j hj)
      exact ⟨x, sk i hx, y, sk j hy, e⟩
    have eq : S = {p} := by
      ext i
      rw [Finset.mem_singleton]
      exact ⟨fun hi => sub hi hp, fun e => e.symm ▸ hp⟩
    -- Its negative piece has to meet every bad cell as well.
    have neg (t) (hb : bad t) : (cell _ t ∩ D p).Nonempty := by
      by_contra hn
      have d : cell _ t ∩ (D p)ᶜ = cell _ t :=
        inter_eq_self_of_subset_left (fun _ hc hd => hn ⟨_, hc, hd⟩)
      apply hb.2.not_ge
      rw [eq, Finset.sum_singleton]
      unfold gain
      rw [d]
      exact (sub_le_sub (measureReal_mono inter_subset_left) le_rfl).trans (B.bound (hb.1 p hp))
    obtain ⟨x, hx, y, hy, e⟩ := compat p hp p _ (cd p) neg
    have xy : x = y := by
      funext q
      rw [← get_eq x q.property, ← get_eq y q.property]
      exact e _ fun i hi => (sub hp hi) ▸ q.property
    exact sd p hy (xy ▸ sk p hx)

private lemma inner {p : Finset Q} (μ : Measure (View p)) [IsFiniteMeasure μ]
    {s : Set (View p)} (hs : MeasurableSet s) {e : ℝ} (he : 0 < e) :
    ∃ K ⊆ s, IsCompact K ∧ μ.real s ≤ μ.real K + e := by
  obtain ⟨K, sub, ck, h⟩ := hs.exists_isCompact_lt_add (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr he).ne'
  have h' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩) h.le
  rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal he.le] at h'
  exact ⟨K, sub, ck, h'⟩

/-- Packing lemma. -/
public lemma sum_le (B : Budget L A μ ν v) (sep : L.Separated) :
    ∑ i ∈ A, ((μ i).real (L.event i) - (ν i).real (L.event i)) ≤ v := by
  rcases A.eq_empty_or_nonempty with e | h
  · rw [e, Finset.sum_empty]
    exact B.nn
  have hc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / A.card / 2
  have hδ : 0 < δ := by unfold δ; positivity
  choose K sk ck hk using fun i => inner (μ i) (L.meas i) hδ
  choose D sd cd hd using fun i => inner (ν i) (L.meas i).compl hδ
  have b := B.compact_bound sep K D ck cd sk sd
  have e : ∑ _i ∈ A, (δ + δ) = ε := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold δ
    rw [add_halves, mul_div_cancel₀ _ hc.ne']
  refine le_trans ?_ (add_le_add b e.le)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have d := hd i
  rw [measureReal_compl (L.meas i)] at d
  rw [measureReal_compl (cd i).measurableSet]
  linarith only [hk i, d]

end Budget

/-- Unsigned packing for consistent path probability laws. -/
public lemma Leaves.prob_le_one {L : Leaves ι Q} (sep : L.Separated) (A : Finset ι)
    (μ : ∀ i, Measure (View (L.path i))) [∀ i, IsProbabilityMeasure (μ i)]
    (cons : ∀ i ∈ A, ∀ j ∈ A, ∀ t, Allowed (L.path i) t → Allowed (L.path j) t →
      (μ i).real (cell _ t) = (μ j).real (cell _ t)) :
    ∑ i ∈ A, (μ i).real (L.event i) ≤ 1 := by
  let B : Budget L A μ (fun _ => 0) 1 :=
    { val := fun i t => (μ i).real (cell _ t)
      nn := zero_le_one
      root := fun _ => measureReal_le_one
      nonneg := fun _ _ => measureReal_nonneg
      consistent := fun hi hj => cons _ hi _ hj _
      split := fun i t q r => by simpa using (cell_split (μ i) Set.univ t q r).le
      bound := fun _ => sub_le_self _ measureReal_nonneg }
  simpa using B.sum_le sep

end OAI.NumberTheory.Langlands.Search.Packing
