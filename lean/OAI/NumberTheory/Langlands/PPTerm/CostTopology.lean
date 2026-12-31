module

public import OAI.NumberTheory.Langlands.PPTerm.Cost
public import Mathlib.Topology.Algebra.Group.Defs

public section

namespace OAI.NumberTheory.Langlands.PPTerm

universe u v

variable {C : Ac.{u}} {X : C} {V : C → Type v}
variable {G : Type*} [AddZeroClass G] [TopologicalSpace G] [ContinuousAdd G]

open Filter Topology

theorem tendsto_cost (t : PPTerm V X) {α : Type*} {l : Filter α}
    {w : α → ∀ {Y}, V Y → G} {v : ∀ {Y}, V Y → G}
    (h : ∀ ⦃Y⦄ (i : V Y), Tendsto (fun a => w a i) l (𝓝 (v i))) :
    Tendsto (fun a => t.cost (w a)) l (𝓝 (t.cost v)) := by
  induction t with
  | var i => exact h i
  | bot | top => exact tendsto_const_nhds
  | sup _ _ a b | inf _ _ a b => exact a.add b
  | map _ _ a | pre _ _ a => exact a

theorem continuous_cost (t : PPTerm V X) {α : Type*} [TopologicalSpace α]
    {w : α → ∀ {Y}, V Y → G}
    (h : ∀ ⦃Y⦄ (i : V Y), Continuous (fun a => w a i)) :
    Continuous (fun a => t.cost (w a)) :=
  continuous_iff_continuousAt.mpr fun a => t.tendsto_cost (fun _ i => (h i).tendsto a)

end OAI.NumberTheory.Langlands.PPTerm
