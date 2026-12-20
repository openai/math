module
public import OAI.NumberTheory.ShaFiniteness.Initial.GaugeSlip
public import OAI.NumberTheory.ShaFiniteness.Gauge.Widen
public import OAI.NumberTheory.ShaFiniteness.Op.Space

/-!
# Opening comparison interface
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

structure GaugeBook (u : Play) (S : Square u.d) (P : RCPortal u.venue S.W) where
  slip (s : S.menu) :
    GaugeSlip P s.val (S.slot s).toFace (S.slot s).enf (S.slot s).toBAction (S.slot s).hot
  res {s t : S.menu} : t.val.Thin s.val →
    (slip s).cold.map (slip t).cold (u.z.res _ _) = S.res s t

class WearTheory : Prop where
  opening (u : Play) (S : Square u.d) (P : RCPortal u.venue S.W) :
    Room u.d.S u.d.n → S.menu = ⊤ → GaugeBook u S P →
    ∀ {C}, 0 ≤ C → S.ThinBound C → Opening (2*C + 32) u.d S.fee

end OAI.NumberTheory.ShaFiniteness.Init
