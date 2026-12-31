module

public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Labels from finite decompositions; finite-partition formulas
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

open Langlands

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S : Type*} [MeasurableSpace S]
  {ι : Type*}

open Classical

/-- Label a finite direct decomposition, with values `v` on the pieces `a`. -/
def ofFinite (s : Finset ι) (a : ι → α) (hi : s.SupIndep a) (hu : s.sup a = ⊤) (v : ι → S) :
    Meter α S :=
  ofCell
    (fun t ↦ (s.filter (v · ∈ t)).sup a)
    (∑ i ∈ s, ENNReal.ofReal (rk (a i) - rk (⊥ : α)) • Measure.dirac (v i))
    (by simp) (by simpa using hu)
    (by
      intro t u _ _
      simp only [mem_inter_iff, Finset.filter_and]
      exact hi.sup_inter (Finset.filter_subset ..) (Finset.filter_subset ..))
    (by
      intro t u _ _
      simp only [mem_union, Finset.filter_or, Finset.sup_union])
    (by
      intro t ht
      rw [(hi.subset (Finset.filter_subset _ _)).rk_sup_sub, Measure.finsetSum_apply,
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (rk_mono bot_le)),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht]
      by_cases v i ∈ t <;> simp [*])

theorem cell_ofFinite {s : Finset ι} {a : ι → α} {v : ι → S} {hi hu} {t}
    [DecidablePred (fun i ↦ v i ∈ t)] (ht : MeasurableSet t) :
    (ofFinite s a hi hu v).cell t = (s.filter (v · ∈ t)).sup a := by
  rw [ofFinite, cell_ofCell ht]
  congr
theorem measure_ofFinite (s : Finset ι) (a : ι → α) (hi hu) (v : ι → S) :
    (ofFinite s a hi hu v).measure =
      ∑ i ∈ s, ENNReal.ofReal (rk (a i) - rk (⊥ : α)) • Measure.dirac (v i) := rfl

theorem cell_singleton_ofFinite [MeasurableSingletonClass S] {s : Finset S} {a : S → α} {hi hu}
    {x} (hx : x ∈ s) :
    (ofFinite s a hi hu id).cell {x} = a x := by
  rw [cell_ofFinite (measurableSet_singleton _),
    show s.filter (id · ∈ ({x} : Set S)) = {x} by ext; simp; exact fun h ↦ h ▸ hx,
    Finset.sup_singleton]

/-- Binary label of a complementary pair. -/
def bit (a b : α) (h : IsCompl a b) : Meter α Bool :=
  ofFinite Finset.univ (fun i ↦ if i then b else a)
    ((Finset.supIndep_univ_bool _).mpr h.1)
    (by
      rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
        Finset.sup_insert, Finset.sup_singleton]
      exact h.sup_eq_top) id

@[simp] theorem cell_bit_false (a b : α) (h) : (bit a b h).cell {false} = a := by
  rw [bit, cell_singleton_ofFinite (Finset.mem_univ _)]
  rfl

@[simp] theorem cell_bit_true (a b : α) (h) : (bit a b h).cell {true} = b := by
  rw [bit, cell_singleton_ofFinite (Finset.mem_univ _)]
  rfl

variable {m : Meter α S} {s : Finset ι} {t : ι → Set S} {x : α}

theorem Splits.inf_cell_biUnion (hx : m.Splits x) (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    x ⊓ m.cell (⋃ i ∈ s, t i) = s.sup (fun i ↦ x ⊓ m.cell (t i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have h := fun j (hj : j ∈ s) ↦ ht j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, hx.inf_cell_union (ht i (Finset.mem_insert_self ..))
      (s.measurableSet_biUnion h), ih h, Finset.sup_insert]

theorem Splits.decompose (hx : m.Splits x) (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hu : ⋃ i ∈ s, t i = univ) :
    s.sup (fun i ↦ x ⊓ m.cell (t i)) = x := by
  rw [← hx.inf_cell_biUnion ht, hu, cell_univ, inf_top_eq]

theorem Splits.finset_sup {f : ι → α} (h : ∀ i ∈ s, m.Splits (f i)) :
    m.Splits (s.sup f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj))

variable (m)

theorem finset_sup_inf_cell {f : ι → α} (h : ∀ i ∈ s, m.Splits (f i)) (t : Set S) :
    s.sup f ⊓ m.cell t = s.sup (fun i ↦ f i ⊓ m.cell t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have hs := fun j (hj : j ∈ s) ↦ h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, Finset.sup_insert,
      (h i (Finset.mem_insert_self ..)).sup_inf_cell (Splits.finset_sup hs), ih hs]

theorem cell_biUnion (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    m.cell (⋃ i ∈ s, t i) = s.sup (fun i ↦ m.cell (t i)) := by
  simpa using m.splits_top.inf_cell_biUnion ht

theorem cell_supIndep (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hd : (s : Set ι).PairwiseDisjoint t) :
    s.SupIndep (fun i ↦ m.cell (t i)) := by
  intro u hu i hi hiu
  have h := fun j (hj : j ∈ u) ↦ ht j (hu hj)
  rw [← cell_biUnion _ h]
  apply m.cell_disjoint (ht i hi) (u.measurableSet_biUnion h)
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hy
  exact Set.disjoint_left.mp (hd hi (hu hj) (by rintro rfl; contradiction)) hx hj'

end OAI.NumberTheory.Langlands.Meter
