module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Narrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleavage
public import OAI.NumberTheory.Langlands.LatticeModifications.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# The cylinder formula survives billing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight

open Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}] {o : Outpost B}

variable (z : Sight s o.sys)

abbrev wheel := z.shot.wheel
abbrev bill := z.shot.x.bill z.r z.A
abbrev socket := z.shot.x.a.port z.v
abbrev wheelSb := Sb (z.shot.eval z.wheel)

def carry {x y} (c : CatWords x y z.A) (v : (z.side x).wheelSb) : z.wheelSb :=
  (z.shot.eval.map (z.shot.gear.mul c.add)).push (z.socket.cyl (z.side y).wheel v)

structure Framed : Prop where
  ready : g.Ready
  key : z.x.Key s
  recSound : z.r.Sound
  written : Written z.r.tray (z.shot.x.chart z.r).book z.shot.gear
  sub : z.A ⊆ z.r.tray.kit.tokens
  plain : z.A.Plain

namespace Framed

variable {z} (h : z.Framed)
include h

lemma costume : z.shot.x.Ready := h.key.shiny.toReady

lemma on : z.On := ⟨h.ready,h.costume.toStaffed⟩

lemma base : z.base ⊆ z.r.tray.badges :=
  h.recSound.names.base_sub h.sub

lemma sectionExists : ∃ t, t ≫ₐ z.bill = aid _ :=
  (h.written.bill_base h.sub h.plain).split_over _
    ((h.costume.valid _ h.recSound).quotient.split h.base)

lemma barrel_epic : z.shot.barrel.Epic := by
  obtain ⟨t,e⟩ := h.sectionExists
  suffices ((z.shot.eval.map t) ≫ₐ z.shot.barrel).Epic from Mor.Epic.of_seq this
  rw [Shot.barrel,← AF.map_seq,e,AF.map_aid]
  exact (Mor.IsIso.aid _).epic

lemma calibrated : z.Calibrated := by
  refine Eq.trans ?_ (z.ker_inlet h.key h.recSound h.base).symm
  have aux {X Y Y' : z.shot.x.B.N} (f : Mor X Y) (t : Mor X Y') (e : ArrowEq f t) :
      (z.shot.eval.map f).ker = (z.shot.eval.map t).ker := by
    cases e; rfl
  exact aux _ _ (h.written.bill_base h.sub h.plain)

variable {x y : Tokens}

lemma side (a : x ⊆ z.A) : (z.side x).Framed :=
  ⟨h.ready,h.key,h.recSound,h.written,a.trans h.sub,fun _ i => h.plain _ (a i)⟩

variable (c : CatWords x y z.A)

omit h [GenericKit] in
private lemma pushed {K : Ac.{0}} [Tensor K] (P : WireSys K) {X X' Y Y' : K}
    (f : Mor X X') (g : Mor Y Y') (v : P.pred X)
    (e : ∃ t, t ≫ₐ g = aid Y') :
    P.map (f ⊗ₐ g) (P.ten.cyl Y v) = P.ten.cyl Y' (P.map f v) := by
  apply le_antisymm (P.ten.map_cyl_le ..)
  rw [← wl_seq_wr, P.map_seq,P.ten.cyl_map]
  apply P.map_mono
  obtain ⟨t,h⟩ := e
  have i := P.map_mono (X ◁ₐ g) (P.ten.cyl_nat t v)
  rwa [← P.map_seq, ← wl_seq,h,tMap_aid,P.map_aid] at i

include c

lemma square :
    (z.shot.wire.mul (z.side x).shot.coin (z.side y).shot.coin).hom ≫ₐ
      z.shot.wire.map (z.coinMul x y) ≫ₐ z.bill =
    (z.side x).bill ⊗ₐ (z.side y).bill ≫ₐ z.shot.gear.mul c.add := by
  erw [← Mor.seq_assoc]
  exact h.costume.bill_cat h.recSound h.written c h.sub h.plain

lemma latch_left (s : (z.crate x y).Sound)
    (a : (z.side x).cut) :
    z.latch (z.earns x y a ⊤) = z.carry c ((z.side x).latch a) := by
  have i := z.narrow x y h.ready s a
  let v := (z.side x).faint ((z.side x).seal a)
  change z.faint _ =
    (z.shot.eval.map (z.shot.wire.map (z.coinMul x y))).push
      (z.shot.port.cyl (z.side y).shot.coin v) at i
  unfold latch carry Shot.barrel
  erw [i,Shot.port,Porthole.pull_cyl]
  erw [← Mor.seq_push, ← AF.map_seq,
    ← Mor.seq_push, ← AF.map_seq, h.square c, AF.map_seq,Mor.seq_push]
  exact congrArg _
    (pushed z.socket.sys (z.side x).bill (z.side y).bill (z.socket.tag v)
      (h.side c.right).sectionExists)

lemma latch_pair (s : (z.crate x y).Sound) {W} {f : z.Film W} (ex : f.Exposed)
    (a : (z.side x).cut) (b : (z.side y).cut) :
    z.latch (z.earns x y a b) =
      z.carry c ((z.side x).latch a) ⊔ z.carry c.symm ((z.side y).latch b) := by
  rw [← h.latch_left c s, ← h.latch_left c.symm s.symm, ← z.alloc x y h.ready s]
  exact combo_latch ex s ..


omit c in
lemma linked (s : (z.crate x y).Sound)
    (d : Disjoint (z.side x).base.slots (z.side y).base.slots) :
    z.Linked (z.side x) (z.side y) := by
  refine ⟨s,Eq.le ?_⟩
  have e : Disjoint (z.side x).w.forget.slots (z.side y).w.forget.slots := by
    simpa [w] using d
  have w : z.w ⊆ z.r.tray.sigils := Badges.withZoom_mono h.base
  exact (((Ordinary.role_iff _ _).mp h.recSound.on_tray).assemble
    h.ready.library s e w).symm

end Framed

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight
