module

public import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Density for profiles in the `L¹` metric

Use `paste_induction`: if a closed condition holds for all scalings by [0,1]
of the envelope and is stable by pasting along primitive cuts (in time
or in label), it holds for every profile under that envelope.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Set Filter _root_.MeasureTheory
open scoped Topology NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
variable (f g : Profile G) {s t : Set (TimeGroup G)}

/-- Use `f` on `s`, `g` outside it. -/
def paste (hs : MeasurableSet s) : Profile G :=
  f.restrict hs + g.restrict hs.compl

lemma paste_mem (hs : MeasurableSet s) {z} (hz : z ∈ s) : f.paste g hs z = f z := by
  simp [paste, hz]

lemma paste_notMem (hs : MeasurableSet s) {z} (hz : z ∉ s) : f.paste g hs z = g z := by
  simp [paste, hz]

lemma paste_le (hs : MeasurableSet s) : f.paste g hs ≤ f ⊔ g := by
  intro x
  by_cases hx : x ∈ s
  · rw [paste_mem _ _ _ hx, sup_apply]; exact le_sup_left
  rw [paste_notMem _ _ _ hx, sup_apply]; exact le_sup_right

/-- Predicate stable by pasting along a set. -/
def PasteClosed (P : Profile G → Prop) (s : Set (TimeGroup G)) : Prop :=
  ∀ {f g}, P f → P g → ∀ hs : MeasurableSet s, P (paste f g hs)

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {P : Profile G → Prop}

lemma PasteClosed.iUnion (hc : IsClosed {f | P f})
    {u : ℕ → Set (TimeGroup G)} (hu : ∀ n, MeasurableSet (u n))
    (hp : ∀ n, PasteClosed P (u n)) : PasteClosed P (⋃ n, u n) := by
  intro f g hf hg h
  let v : ℕ → Profile G := Nat.rec g fun n h => f.paste h (hu n)
  have step n : v (n+1) = f.paste (v n) (hu n) := rfl
  refine hc.mem_of_tendsto (f := v) (b := atTop) ?_ (.of_forall fun n => ?_)
  · apply tendsto_of_dominated (f ⊔ g)
    · refine .of_forall fun x => tendsto_nhds_of_eventually_eq ?_
      by_cases hx : x ∈ ⋃ n, u n
      · rw [paste_mem _ _ _ hx]
        obtain ⟨n,hn⟩ := mem_iUnion.mp hx
        filter_upwards [eventually_ge_atTop (n+1)] with j hj
        induction j, hj using Nat.le_induction with
        | base => rw [step, paste_mem _ _ _ hn]
        | succ j _ ih =>
          rw [step]
          by_cases hj : x ∈ u j
          · rw [paste_mem _ _ _ hj]
          rw [paste_notMem _ _ _ hj, ih]
      rw [paste_notMem _ _ _ hx]
      rw [mem_iUnion, not_exists] at hx
      refine .of_forall fun j => ?_
      induction j with
      | zero => rfl
      | succ j ih => rw [step, paste_notMem _ _ _ (hx j), ih]
    · refine .of_forall fun n => ?_
      induction n with
      | zero => exact le_sup_right
      | succ n ih => exact (paste_le _ _ (hu n)).trans (sup_le le_sup_left ih)
  · induction n with
    | zero => exact hg
    | succ n ih => exact hp n hf ih _

omit [TopologicalSpace G] [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Primitive cuts: left of a time threshold, or a measurable label set. -/
def IsPrimitive (s : Set (TimeGroup G)) : Prop :=
  (∃ x : ℝ, s = {z | z.1.toAdd ≤ x}) ∨
    ∃ t : Set G, MeasurableSet t ∧ s = Prod.snd ⁻¹' t

omit [TopologicalSpace G] [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma IsPrimitive.meas (h : IsPrimitive s) : MeasurableSet s := by
  rcases h with ⟨x,rfl⟩ | ⟨t,ht,rfl⟩
  · exact measurableSet_le (show Measurable (fun z : TimeGroup G => z.1.toAdd) from measurable_fst) measurable_const
  · exact ht.preimage measurable_snd

lemma pasteClosed_of_primitive (hc : IsClosed {f | P f})
    (hp : ∀ u, IsPrimitive u → PasteClosed P u) : PasteClosed P s := by
  let m : MeasurableSpace (TimeGroup G) := {
    MeasurableSet' := fun u ↦ MeasurableSet u ∧ PasteClosed P u
    measurableSet_empty := by
      refine ⟨.empty, fun {f g} _ hg h => ?_⟩
      have : f.paste g h = g := coe_injective (funext fun _ ↦ paste_notMem _ _ _ (notMem_empty _))
      exact this.symm ▸ hg
    measurableSet_compl := by
      rintro u ⟨hu, pu⟩
      refine ⟨hu.compl, fun {f g} hf hg h => ?_⟩
      have : f.paste g h = g.paste f hu := by
        ext z
        by_cases hz : z ∈ u <;> simp [paste, hz]
      rw [this]
      exact pu hg hf hu
    measurableSet_iUnion := fun u hu =>
      ⟨.iUnion (fun i => (hu i).1),
       PasteClosed.iUnion hc (fun i => (hu i).1) (fun i => (hu i).2)⟩
  }
  have aux {u} (h : IsPrimitive (G := G) u) : MeasurableSet[m] u := ⟨h.meas, hp u h⟩
  have fst : Measurable[m] (fun z ↦ z.1.toAdd) := measurable_of_Iic fun x => aux (.inl ⟨x,rfl⟩)
  have snd : Measurable[m] (fun z ↦ z.2) := fun t ht => aux (.inr ⟨t,ht,rfl⟩)
  have both : @Measurable _ _ m Prod.instMeasurableSpace (@id (TimeGroup G)) :=
    (show Measurable[m] (fun z => z.1) from fst).prodMk snd
  intro f g hf hg hs
  have : MeasurableSet[m] s := both hs
  exact this.2 hf hg hs

variable {f}

lemma paste_pointwise (hc : IsClosed {f | P f})
    (hp : ∀ u, IsPrimitive u → PasteClosed P u) (b : Profile G)
    (d : ℕ → Profile G) (hd : ∀ n, P (d n)) (hb : ∀ n, d n ≤ b)
    (h : ∀ x ε, 0 < ε → ∃ n, dist (d n x) (f x) < ε) : P f := by
  have hs (g k : Profile G) : MeasurableSet {x | dist (g x) (f x) ≤ dist (k x) (f x)} :=
    measurableSet_le (g.measurable.dist f.measurable) (k.measurable.dist f.measurable)
  let v : ℕ → Profile G := Nat.rec (d 0) fun n a => (d n).paste a (hs (d n) a)
  have vs n : v (n+1) = (d n).paste (v n) (hs _ _) := rfl
  refine hc.mem_of_tendsto (f := v) (b := atTop) ?_ (.of_forall fun n => ?_)
  · apply tendsto_of_dominated b
    · refine .of_forall fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
      have val n : dist (v (n+1) x) (f x) = min (dist (d n x) (f x)) (dist (v n x) (f x)) := by
        rw [vs]
        by_cases hx : dist (d n x) (f x) ≤ dist (v n x) (f x)
        · rw [paste_mem, min_eq_left hx]
          exact hx
        rw [paste_notMem, min_eq_right (not_le.mp hx).le]
        exact hx
      obtain ⟨n,hn⟩ := h x ε hε
      filter_upwards [eventually_ge_atTop (n+1)] with j hj
      induction j, hj using Nat.le_induction with
      | base => rw [val]; exact lt_of_le_of_lt (min_le_left ..) hn
      | succ j _ ih => rw [val]; exact lt_of_le_of_lt (min_le_right ..) ih
    · refine .of_forall fun n => ?_
      induction n with
      | zero => exact hb _
      | succ n ih => exact (paste_le _ _ (hs ..)).trans (sup_le (hb n) ih)
  · induction n with
    | zero => exact hd _
    | succ n ih => exact pasteClosed_of_primitive hc hp (hd n) ih _

open TopologicalSpace in
lemma paste_induction (hc : IsClosed {f | P f})
    (hp : ∀ u, IsPrimitive u → PasteClosed P u) {b : Profile G}
    (hb : ∀ c : ℝ≥0, c ≤ 1 → P (c • b)) (hf : f ≤ b) : P f := by
  let d := denseSeq (Iic (1:ℝ≥0))
  refine paste_pointwise hc hp b (fun n => (d n).1 • b)
    (fun n => hb _ (d n).2) ?_ ?_
  · intro n x
    change (d n).1.val * b x ≤ _
    exact mul_le_of_le_one_left (b.nonneg x) (show (d n).1 ≤ 1 from (d n).2)
  intro x ε hε
  let s := {c : Iic (1:ℝ≥0) | dist ((c.val:ℝ) * b x) (f x) < ε}
  change ∃ n, d n ∈ s
  apply (denseRange_denseSeq _).exists_mem_open
  · exact isOpen_lt (by fun_prop) continuous_const
  let c : ℝ≥0 := ⟨f x / b x, div_nonneg (f.nonneg _) (b.nonneg _)⟩
  have hc : c ≤ 1 := div_le_one_of_le₀ (hf x) (b.nonneg x)
  refine ⟨⟨c,hc⟩, ?_⟩
  have : f x / b x * b x = f x := by
    rcases (show 0 ≤ b x from b.nonneg x).eq_or_lt with h|h
    · rw [← h, mul_zero]
      exact le_antisymm (f.nonneg _) ((hf x).trans_eq h.symm)
    exact div_mul_cancel₀ _ h.ne'
  change dist (f x / b x * b x) (f x) < ε
  rwa [this, dist_self]

end OAI.NumberTheory.Langlands.Profile
