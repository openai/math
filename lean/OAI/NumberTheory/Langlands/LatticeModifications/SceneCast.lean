module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-! # Seed-test compatibility -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  (B : Playbill M D ι)

def edgeMX {x y} (a : B.seeds.edge x y) (p : B.edict.Packet) :=
  B.stampMX (B.grove.mx _ a) p.val

def packetMX (x : B.seeds.Obj) (p q : B.edict.Packet) (f : MX M p.val.box q.val.box) :=
  f.wl (B.context x).sheet.box

structure Cast : Prop where
  marked (x : B.seeds.Obj) (p : B.edict.Packet) :
    Marked B.edict.st B.stamp.mark (B.plate x p.val)
  print (x) : B.test.Print (B.roll.live x) (B.roll.obj x) (B.roll.map x)
  map (x) {p q : B.edict.Packet} {f} :
    B.edict.program.Go false p.val q.val f →
    B.roll.live x p → B.roll.live x q →
    B.roll.map x (B.edict.program.arrow p q f) =
      B.reader.map _ _ (B.packetMX x p q f)
  pass {a : Passage M D} :
    a.Admits B.edict →
    ∀ {x y} (e : B.seeds.edge x y) (p : B.edict.Packet),
      B.roll.live x p → B.roll.live y p →
      a.pass false (B.plate x p.val) (B.plate y p.val) (B.edgeMX e p)
  swap {x y} (e : B.seeds.edge x y) {p q : B.edict.Packet} {f} :
    B.edict.program.Go false p.val q.val f →
      ((B.edgeMX e p).seq (B.packetMX y p q f)).Same B.edict.st.U
        ((B.packetMX x p q f).seq (B.edgeMX e q))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill


namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT

class CastLaw : Prop where
  cast {I D ι : Type} [AddCommGroup D] {M : Machine I} {B : Playbill M D ι} {b} :
    B.Stocked b → B.Cast

namespace PIT.Playbill

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι} {b : ℕ}

theorem Setup.pass_packet (s : B.Setup) {a : Passage M D}
    (v : a.Admits B.edict) {x} {p q : B.edict.Packet} {f k}
    (h : B.roll.live x p) (h' : B.roll.live x q)
    (g : B.edict.program.Go k p.val q.val f) :
    a.pass k (B.plate x p.val) (B.plate x q.val) (B.packetMX x p q f) :=
  v.go _ (s.context _) (s.use _ p) (s.use _ q) p.ok q.ok h h' g

variable [CastLaw]

namespace Stocked

variable (s : B.Stocked b)
include s

theorem cast : B.Cast := CastLaw.cast s

theorem lit {x} {p : B.edict.Packet} (h : B.roll.live x p) :
    Lit B.edict.st B.edict.head (B.plate x p.val) :=
  ⟨⟨_,s.cast.marked x p⟩,h⟩

theorem correct : B.studio.Correct b := by
  refine ⟨s.rich,s.cast.print,s.toSetup.tail s.basic.heading,?_⟩
  obtain ⟨a,v,r⟩ := s.verified.via
  have k := v.toAdmits
  change B.roll.Natural
  intro x y e p q z h i j l
  have g := B.edict.program.go_rep z
  obtain ⟨u,f⟩ := r.seq (s.lit h) (s.lit j) (s.lit l)
    (s.cast.pass k e p h j) (s.toSetup.pass_packet k j l g)
  have f' := (r.seq (s.lit h) (s.lit i) (s.lit l)
    (s.toSetup.pass_packet k h i g) (s.cast.pass k e q i l)).2
  exact f'.symm.trans (((r.same (s.lit h) (s.lit l) u (s.cast.swap e g)).2.symm).trans f)

end Stocked

theorem Production.valid {L} (s : B.Production L b) : B.studio.Valid L b :=
  ⟨s.toStocked.correct,s.inside,s.plank⟩

end PIT.Playbill
end OAI.NumberTheory.Langlands.LatticeModifications
