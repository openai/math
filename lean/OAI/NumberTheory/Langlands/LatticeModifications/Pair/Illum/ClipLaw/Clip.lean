module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Trailer

/-! # Clip service: trailers for a ringing loop -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG

class ClipLaw : Prop where
  trailer {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {A : f.S.Request} {p s F G} {i : (f.S.theme I).Pad U}
    {c : Seal.Mode} :
    f.Bright →
    Loop.Ringing U f.y p s A F G →
    Loop.Fits A F G i →
    ∀ (b : StarFinder f U F i.data c) {e : Spool f U} (k : Mount e b.focus)
      (r : Lens b.focus) {a : (f.bare U F i.data c).Scope} (v : a.Open),
      Nonempty (Trailer (f.accel c A F G i) k r v)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
