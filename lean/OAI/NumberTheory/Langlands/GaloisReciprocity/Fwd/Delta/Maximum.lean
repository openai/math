module

public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Order.Zorn
import Mathlib.Tactic.LinearCombination

/-!
# Short maximum argument

Greatest optimizer for an upper-semicontinuous supermodular (real-valued)
objective on a closed nonempty sublattice of cuts.
-/

public section

open Filter Set

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

private theorem maximal_closed {α : Type*} [CompleteLattice α] [TopologicalSpace α]
    [SupConvergenceClass α] {s : Set α} (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ x, Maximal (· ∈ s) x := by
  obtain ⟨x, hx⟩ := hne
  refine Exists.imp (fun _ hy => hy.2) (zorn_le_nonempty₀ s ?_ x hx)
  intro c hc hchain x hx
  have : Nonempty c := ⟨⟨x, hx⟩⟩
  have : IsDirectedOrder c := ⟨directedOn_iff_directed.mp hchain.directedOn⟩
  refine ⟨⨆ i : c, (i : α), hs.mem_of_tendsto (tendsto_atTop_iSup fun _ _ h => h)
    (.of_forall fun i => hc i.property), ?_⟩
  exact fun z hz => le_iSup (fun i : c => (i : α)) ⟨z, hz⟩

variable {L : Type*} [CompleteLattice L] [Ranked L] [MetricSpace L] [RankMetric L]
  [RankCC L]

attribute [local instance] RankMetric.supConvergenceClass RankMetric.infConvergenceClass

/-- Greatest optimizer on a closed nonempty sublattice. Here using closed
upper-level sets for both usc and closedness (of enough of the domain). -/
theorem exists_maximum {g : L → ℝ} {s : Set L} (hne : s.Nonempty)
    (hcl : ∀ t, IsClosed {x | x ∈ s ∧ t ≤ g x})
    (hsup : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s)
    (hinf : ∀ x ∈ s, ∀ y ∈ s, x ⊓ y ∈ s)
    (hmod : ∀ x ∈ s, ∀ y ∈ s, g x + g y ≤ g (x ⊔ y) + g (x ⊓ y)) :
    ∃ m ∈ s, (∀ x ∈ s, g x ≤ g m) ∧ (∀ x ∈ s, g m ≤ g x → x ≤ m) := by
  -- Friendly cuts: those increasing objective when joined.
  let F := {x | x ∈ s ∧ ∀ y ∈ s, g y ≤ g (y ⊔ x)}
  have friendly {x} (hx : x ∈ s) (h : ∀ y ∈ s, y ≤ x → g y ≤ g x) : x ∈ F := by
    refine ⟨hx, fun y hy => ?_⟩
    linear_combination hmod y hy x hx + h _ (hinf y hy x hx) inf_le_right
  -- They occur at all upper levels by taking minimal elements.
  have plenty (x) (hx : x ∈ s) : ∃ y ∈ F, g x ≤ g y := by
    obtain ⟨y, ⟨hy, hy'⟩, minimal⟩ :
        ∃ y : L, Minimal (fun z => z ∈ s ∧ g x ≤ g z) y :=
      maximal_closed (α := Lᵒᵈ) (hcl _) ⟨x, hx, le_rfl⟩
    refine ⟨y, friendly hy ?_, hy'⟩
    intro z hz hzy
    rcases le_total (g z) (g x) with h | h
    · exact h.trans hy'
    · exact le_of_eq (congrArg g (le_antisymm hzy (minimal ⟨hz, h⟩ hzy)))
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty F := by
    obtain ⟨y, hy, -⟩ := plenty x₀ hx₀
    exact ⟨⟨y, hy⟩⟩
  have : IsDirectedOrder F := by
    refine ⟨directedOn_iff_directed.mp (show DirectedOn (· ≤ ·) F from ?_)⟩
    intro x hx y hy
    refine ⟨x ⊔ y, ⟨hsup x hx.1 y hy.1, ?_⟩, le_sup_left, le_sup_right⟩
    intro z hz
    rw [← sup_assoc]
    exact (hx.2 z hz).trans (hy.2 _ (hsup z hz x hx.1))
  -- Thus their supremum works.
  let m := ⨆ i : F, (i : L)
  have best (x) (hx : x ∈ s) : m ∈ s ∧ g x ≤ g m := by
    refine (hcl (g x)).mem_of_tendsto
      (tendsto_atTop_iSup (f := fun i : F => (i : L)) fun _ _ h => h) ?_
    obtain ⟨y, hy, hxy⟩ := plenty x hx
    filter_upwards [eventually_ge_atTop (⟨y, hy⟩ : F)] with i hi
    exact ⟨i.property.1, hxy.trans (by
      simpa only [sup_eq_right.mpr (show y ≤ i from hi)] using i.property.2 y hy.1)⟩
  refine ⟨m, (best x₀ hx₀).1, fun x hx => (best x hx).2, fun x hx h => ?_⟩
  have hxF := friendly hx fun y hy _ => (best y hy).2.trans h
  exact le_iSup (fun i : F => (i : L)) ⟨x, hxF⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
