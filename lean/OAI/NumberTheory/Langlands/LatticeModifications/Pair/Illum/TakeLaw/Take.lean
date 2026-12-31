module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Hear
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera

/-! Take team interface -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Emission Supply PIT

class TakeLaw : Prop where
  echo {I J : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    {V : UFrame J} [Forge.DialLaw] [DayLaw] [BareLaw]
    (r : Reflex f U V) (a : r.A) (b : r.B)
    (c : Currency a.ready.tails b.ready.tails (f.slow r.r))
    (e : Spool f U) (l : Lens a.focus) {s : r.left.Scope} (i : s.Eye) {w}
    (h : r.F.White w)
    (peer : (a.focus.gaze i.p).code = (a.focus.gaze (r.start.eye h).p).code) :
    let G := b.focus.Γ (r.stop.eye h).p
    ∃ (g : PrismGel c.pays (a.focus.gaze i.p) (.ofMap r.go) (b.focus.gaze (r.stop.eye h).p))
      (k : IsoA (f.slow r.r (f.see U (l.wire i))) (G r.right.seed)),
      (f.slow r.r).map (l.read i).hom ≫ₐ (g.flash.app r.left.seed).hom ≫ₐ
        G.map r.reel.atSeat.hom = k.hom ∧
      ∀ t, chord t (f.run r.r (l.wire i)) ≫ₐ k.hom = k.hom ≫ₐ G.map (r.right.song t)


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
