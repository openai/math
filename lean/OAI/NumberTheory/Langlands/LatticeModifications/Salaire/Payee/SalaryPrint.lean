module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Print
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
Receipt print from Sailing.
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

theorem global (s : Staffed x U m Y) (a : g.Seed) :
    (g.B.context a).Global g.E := by
  have h := s.final s.canon
  have p := a.1.property.parcel a.2
  exact ⟨h.to_context p, fun q ok => h.to_use p ok.1 s.scenery.roles_disjoint⟩

theorem print [Upper.Theorem] (s : Staffed x U m Y)
    {c : Crew g.M g.D} (sound : c.Sound g.E True)
    {r : Reader g.M g.D} {h} (sail : r.Sailing g.E h g.t)
    (a : g.Seed) :
    g.studio.test.Print ((g.B.context a).live g.E h) (r.see g.E (g.B.context a)) (r.view g.E (g.B.context a)) := by
  have pick := g.global s a
  have ok := sail.global pick
  exact ⟨⟨fun {a} => ok.id a, fun {_ _ _} => ok.comp, fun {_ _} => ok.add⟩, Upper.Theorem.voyage sound sail pick⟩

/-- Any overriding eligibility predicate that holds for total labels
high in g's cone gives a tail. -/
theorem tail (v : g.head.Valid Y) {p : Qty → g.D → Prop} (c)
    (good : ∀ w d, Y.supports w → g.head.cone.Pos (Lab.qr (g.head.label w d) - c) → p w d)
    (a : g.Seed) :
    g.studio.test.Tail (fun q => p (g.width a q) (g.fee a q)) := by
  refine ⟨c - Lab.qr (g.head.label (g.grain a).width a.2), fun q pq => ?_⟩
  change p _ _
  erw [width_eq, fee_eq]
  refine good _ _ (a.1.property.width.supports.add (g.parcel q).approaches.supports) ?_
  rw [v.label_add, map_add]
  rwa [sub_sub_eq_add_sub, add_comm] at pq

end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
