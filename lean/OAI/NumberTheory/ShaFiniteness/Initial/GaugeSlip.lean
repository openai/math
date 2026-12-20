module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint

/-!
# Station footprint for gauge comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Play

/-- Station trace on one slot, independent of coats. -/
structure GaugeSlip {u : Play} {W : WC u.d.wt} (P : RCPortal u.venue W) (s : Stamp)
    (F : W.Face) (enf : F.Bases) (action : BAction u.d F.obj)
    (act : ∀ v, u.d.Bop → (F.loc v).Hom (F.loc v)) where
  cold : P.cold.Link (u.z.X (lip s)) F.obj
  can (v : FinPlace u.d.K) :
    (P.hot v).Link (u.z.Y (lip s) (std v.1) .canon) (F.loc v)
  sep (v : FinPlace u.d.K) :
    (P.hot v).Link (u.z.Y (lip s) (std v.1) .sep) (F.loc v)
  base_can (v) : (can v).base = F.base v
  base_sep (v) : (sep v).base = enf v
  changeY (v) : (can v).map (sep v) (u.z.changeY _ _ _ _) = (F.loc v).id
  red (v) (U) :
    (sep v).Models (u.z.paint _ _ .sep U) (F.red v (cold.cut U))
  playX (T : u.d.Bop) : cold.map cold (u.playX _ T) = action.act T
  playY {T : u.d.Bop} : T.Good → ∀ v,
    (sep v).map (sep v) (u.playY _ _ _ _ T) = act v T

end OAI.NumberTheory.ShaFiniteness.Init
