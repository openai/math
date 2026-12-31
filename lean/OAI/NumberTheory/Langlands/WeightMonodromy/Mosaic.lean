module

public import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Assembling a mosaic picked by a simple function

To establish identities and estimates about these objects, we can
typically just use induction on measurable regions on which the simple
function is constant, pasted arbitrarily. Designed for assembling
entropy jets with folded piecewise word.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mosaic

open MeasureTheory Set

variable {X Y Z L : Type*} [MeasurableSpace X]

/-- Binary partition induction over a region, reducing to the case
where the simple function is constant. -/
@[elab_as_elim]
lemma divide (f : SimpleFunc X Y)
    {P : Set X → Prop} {S : Set X} (hS : MeasurableSet S)
    (nil : P ∅)
    (const : ∀ U ⊆ S, MeasurableSet U → ∀ x ∈ U, (∀ y ∈ U, f y = f x) → P U)
    (union : ∀ U ⊆ S, MeasurableSet U → ∀ V ⊆ S, MeasurableSet V →
      Disjoint U V → P U → P V → P (U ∪ V)) :
    P S := by
  suffices hs : ∀ K : Finset Y, ∀ U ⊆ S, MeasurableSet U → (∀ y ∈ U, f y ∈ K) → P U from
    hs f.range S (subset_refl _) hS fun x _ => f.mem_range_self x
  classical
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro U _ _ h
    simpa only [eq_empty_of_forall_notMem fun y hy => Finset.notMem_empty _ (h y hy)] using nil
  | insert i K _ ih =>
    intro U hsub hu h
    let A := f ⁻¹' {i}
    have ma : MeasurableSet A := f.measurableSet_fiber i
    have l : U ∩ A ⊆ S := inter_subset_left.trans hsub
    have r : U \ A ⊆ S := sdiff_subset.trans hsub
    rw [← inter_union_sdiff U A]
    refine union _ l (hu.inter ma) _ r (hu.diff ma) ?_ ?_ (ih _ r (hu.diff ma) ?_)
    · exact disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
    · rcases (U ∩ A).eq_empty_or_nonempty with h|⟨x,hx⟩
      · rwa [h]
      · refine const _ l (hu.inter ma) x hx ?_
        exact fun y hy => (show f y = i from hy.2).trans (show f x = i from hx.2).symm
    · exact fun y hy => (Finset.mem_insert.mp (h y hy.1)).resolve_left hy.2

variable [SemilatticeSup L] [OrderBot L]

/-- Assemble local values indexed by a simple function.
Useful even before proving additivity. -/
def assemble (ν : Y → Set X → L) (f : SimpleFunc X Y) (S : Set X) : L :=
  f.range.sup fun i => ν i (S ∩ f ⁻¹' {i})

variable {ν : Y → Set X → L}

lemma assemble_le (f : SimpleFunc X Y) (S : Set X) (l : L) :
    assemble ν f S ≤ l ↔ ∀ x, ν (f x) (S ∩ f ⁻¹' {f x}) ≤ l := by
  simp [assemble, SimpleFunc.mem_range]

lemma assemble_nil (f : SimpleFunc X Y)
    (hn : ∀ x, ν (f x) ∅ = ⊥) :
    assemble ν f ∅ = ⊥ := by
  apply bot_unique; rw [assemble_le]; simp [hn]

lemma assemble_const (f : SimpleFunc X Y) (hn : ∀ x, ν (f x) ∅ = ⊥)
    {S : Set X} {x : X} (h : ∀ y ∈ S, f y = f x) :
    assemble ν f S = ν (f x) S := by
  have e : S ∩ f ⁻¹' {f x} = S := inter_eq_self_of_subset_left h
  apply le_antisymm
  · rw [assemble_le]
    intro z
    by_cases hz : f z = f x
    · rw [hz,e]
    rw [show S ∩ f ⁻¹' {f z} = ∅ from eq_empty_of_forall_notMem fun y hy =>
      hz ((show f y = f z from hy.2).symm.trans (h y hy.1)), hn]
    exact bot_le
  · have h' := (assemble_le f S (assemble ν f S)).mp le_rfl x
    rwa [e] at h'

/-- Compatible with unions: it suffices to check at constant inputs. -/
lemma assemble_union (f : SimpleFunc X Y) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ x U V, MeasurableSet U → MeasurableSet V → U ⊆ S → V ⊆ T →
      (∀ y ∈ U ∪ V, f y = f x) →
      ν (f x) (U ∪ V) = ν (f x) U ⊔ ν (f x) V) :
    assemble ν f (S ∪ T) = assemble ν f S ⊔ assemble ν f T := by
  unfold assemble
  rw [← Finset.sup_sup]
  refine Finset.sup_congr rfl ?_
  rw [SimpleFunc.forall_mem_range]
  intro x
  rw [Pi.sup_apply, union_inter_distrib_right]
  exact h x _ _ (hS.inter (f.measurableSet_fiber _)) (hT.inter (f.measurableSet_fiber _))
    inter_subset_left inter_subset_left fun _ hy => hy.elim And.right And.right

end OAI.NumberTheory.Langlands.WeightMonodromy.Mosaic
