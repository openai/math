module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.WeaveBook

/-!
# The annual price in the horizontal dress
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise
open Couture Stereo Supply
open scoped Ac

abbrev packet (t : Tray) (A : Tokens) := (t.base A).withZoom t.badgeZoom

private lemma packet_cat {t : Tray} (n : t.Names) {A B C : Tokens}
    (c : CatWords A B C) (s : C ⊆ t.kit.tokens) :
    CatWords (packet t A) (packet t B) (packet t C) := by
  have d := n.takes_base.cat c s
  refine ⟨Finset.disjoint_left.mpr ?_,
    (Badges.union_withZoom ..).symm.trans (congrArg (fun a => Badges.withZoom a t.badgeZoom) d.eq)⟩
  rintro ⟨b,z⟩ l r
  exact Finset.disjoint_left.mp d.disj (Badges.mem_withZoom.mp l).1 (Badges.mem_withZoom.mp r).1

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}]
variable (h : Hallway M g) (d : RankDress X.op M)

abbrev Paid (r : (B.script S X).Record) (A L C : Tokens)
    (p : B.Cuts S X (packet r.tray C)) : Prop :=
  Slot.Tatted (X.pre ((B.lib S).mul (packet r.tray A) (packet r.tray L) (packet r.tray C)) p)

theorem price [Lander.PrintedKit]
    (ready : g.Ready) (key : (h.look d).y.Key h.shop)
    {r : (B.script S X).Record} (sound : r.Sound)
    {A L C : Tokens} {U V : B.N.op}
    (c : CatWords A L C) (sub : C ⊆ r.tray.kit.tokens) (plain : C.Plain)
    {p : B.Cuts S X (packet r.tray C)} (paid : Paid r A L C p ∨ Paid r L A C p) :
    let x := snap h d r A U
    let y := snap h d r L V
    let z := snap h d r C (U ⊗ₒ V)
    ∀ m : Mor (x.shot.cell ⊗ₒ y.shot.cell) z.shot.cell,
      m.IsIso →
      Pane (zip (z.shot.gear.mul c.add) (z.x.wire.mul U V).hom)
        m x.shot.launch y.shot.launch z.shot.launch →
      ∃ q, d.console.w.F.sub q =
        (d.console.w.F.map (realize d.m.wire.contract m)).pull (z.speak p) ∧
        Pair.RectApprox q 0 := by
  intro x y z m hm cell
  let G := d.m.wire.contract
  have := lengths h d key ready
  have v : Sealed (realize G m) (flash z (negative h d) p) := by
    refine credit (z := z) (A := A) (L := L) (X := U) (Y := V)
      (negative h d) ready p m (IsoA.refl _) ⟨packet_cat sound.names c sub,paid⟩ c ?_ ?_
    · have k := key.shiny.toReady
      exact k.bill_cat sound (Lander.PrintedKit.written k _ sound) c sub plain
    · have e : realize z.x.wire (IsoA.refl (U ⊗ₒ V)).hom = (z.x.wire.mul U V).hom := by
        change _ ≫ₐ z.x.wire.map (aid _) = _
        rw [AF.map_aid,Mor.seq_aid]
      rw [e]
      exact cell
  have iso : (realize G m).Monic := (G.mul ..).hom_monic.seq (G.iso hm.iso).hom_monic
  refine ⟨_,?_,v.pull iso⟩
  rw [d.console.scales.exact.sub_pull, speaks]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
