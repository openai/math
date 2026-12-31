module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay.Sample

/-! Movie team interface -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Emission Supply PIT

class MovieLaw : Prop where
  path {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I} [U.CI]
    [Forge.DialLaw] [DayLaw] [BUP.Law]
    (r : Relay f U) (bf : f.Bright)
    (a : r.H) (b : r.L) (d : r.R)
    {s : r.home.Scope} (i : s.Eye) (h : r.F.White i.w)
    (q : r.Truss) (c : Currency b.ready.tails (f.vault_tails U) q.E) :
    let X := a.focus.gaze i.p
    let Y := b.focus.gaze (r.slow.stop.eye h).p
    X.code = (a.focus.gaze (r.slow.start.eye h).p).code ∧
    ∃ k : r.cat.book.C ⟶ (f.vault U).metal.C,
      r.cat.bup.Via (f.bankvault U) id (fun _ => X.code) k ∧
      Y.code ≫ c.post = (r.walk ≫ r.exit) ≫ k


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
