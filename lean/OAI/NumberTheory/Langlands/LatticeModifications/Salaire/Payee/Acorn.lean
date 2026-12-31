module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh

/-!
Rank-one tester grains at any supported width.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Payee
variable (g : Payee x U m Y)

structure Acorn where
  y : Grain g.M.N
  d : g.D
  test : ParcelTest x U m Y (y.sheet d)
  rank : Ranks U y 1

namespace Acorn
variable {g} (j : g.Acorn)
@[instance_reducible] def packet : g.Packet := ⟨j.y.sheet j.d, ⟨j.test, trivial⟩⟩

lemma rank_packet :
    g.studio.test.rank j.packet = 1 := by
  change limUnder U.f (weight g.M j.y.box) = _
  apply Tendsto.limUnder_eq
  exact j.rank.congr' (.of_forall fun i => (weight_word g.M _ _ i).symm)

lemma label_packet : g.studio.test.label j.packet = g.head.label j.y.width j.d := rfl
end Acorn

omit [Serre.Available] in
private theorem orchard {M : Machine I} (H : Hedge M)
    (stock : WellStocked H.st.U H.st.K H.st.F) (role : HasRole H.st.U H.roles)
    {v} (pos : H.st.F.supports v) :
    ∃ y, H.Grown y ∧ y.width = v ∧ Ranks H.st.U y 1 := by
  obtain ⟨_, l⟩ := stock.has_heading
  have h : Usage H.st.U H.st.K H.st.F H.roles (fun _ => ∅) := .empty
  obtain ⟨W, g, per⟩ := l.leading.refill role h.spare.batchSpare h.valid (.const l.1 pos)
  refine ⟨⟨W, v, fun _ => tUnit _⟩, ⟨g, (Approaches.const pos).congr (per.mono fun _ t => t.2.2.symm),
    1, .of_forall fun i => (M.bench i).rank_unit.le⟩, rfl,
    tendsto_const_nhds.congr' (.of_forall fun i => (M.bench i).rank_unit.symm)⟩

theorem exists_acorn (s : Staffed x U m Y) {v} (pos : Y.supports v) (d : g.D) :
    ∃ j : g.Acorn, j.y.width = v ∧ j.d = d := by
  let H : Hedge g.M := {g.hedge with roles := x.scenery.rolesTest}
  obtain ⟨y, k, v, r⟩ := orchard H s.aboard.stock s.scenery.rolesTest.has pos
  exact ⟨⟨y, d, k.parcel d, r⟩, v, rfl⟩

theorem exists_seed (s : Staffed x U m Y) {v} (pos : Y.supports v) (d : g.D) :
    ∃ a : g.Seed, (g.grain a).width = v ∧ a.2 = d ∧ Ranks U (g.grain a) 1 := by
  obtain ⟨y, k, v, r⟩ := orchard g.hedge s.aboard.stock s.scenery.rolesSeed.has pos
  exact ⟨(⟨y, k⟩, d), v, rfl, r⟩

end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
