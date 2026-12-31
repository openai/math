module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Blink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Hears.Audition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.PorticoFee

/-!
# A portico hears both physical readouts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Ordnance
namespace Portico
variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {r : Reed S} {s : Reed S'} {X : A.Cell r.layer} {Y : B.Cell s.layer}
  {U : Space R.k} {src : U ⟶ X.M.space}
  {σ : A.D.Stone → B.D.Stone} {dot : Badge S' R.home → Badge S R.home → Prop}

def Flashes (P : Portico X.M Y.M src) (σ : A.D.Stone → B.D.Stone)
    (dot : Badge S' R.home → Badge S R.home → Prop) (p : Scan A.D r) (q : Scan B.D s) :=
  ∀ (z : X.M.port src R.home) (b b' d), dot b' b →
    r.dry (X.M.special.map.app z.val.1) = p.pick b.inspector d →
    s.layer.spBase.app (P.top.app z) = (S'.forget le_top).app b'.data →
    s.dry (P.top.app z) = q.pick b'.inspector (σ d)

lemma view_fee [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [VNearAPI R.k]
    (a : A.Body) (b : B.Body) (vr : r.Valid) (vs : s.Valid)
    {P : Portico X.M Y.M src} {rel} (hear : P.Hears σ dot rel)
    {p q} (flash : P.Flashes σ dot p q)
    {c : A.Call} {e : B.Call} (hc : c.Available) (he : e.Available) (h : rel e c) (d) :
    X.view p c (P.fee d) = Y.view q e d := by
  obtain ⟨⟨x,y,tx,bx,red,pick⟩⟩ := a.blink vr hc X p
  have : IsLocalRing c.F.ring := inferInstanceAs (IsLocalRing (unitBall c.F.K))
  have t : ¬ IsUnit (X.M.param.val x) := by
    rw [show X.M.param.val x = c.t from tx]
    exact fun hu => hc.2.ne (unitBall.isUnit_iff.mp hu)
  obtain ⟨u,rfl⟩ := P.cover.local_lift t
  obtain ⟨v,bv,ed,g⟩ := hear c e hc he h u tx bx
  let z : X.M.port src R.home :=
    ⟨(y,U.map c.F.red u),by rw [src.naturality,red]⟩
  have base : s.layer.spBase.app (P.top.app z) = (S'.forget le_top).app v.badge.data := by
    change s.layer.base.app (Y.M.map.app (P.tgt.app (U.map c.F.red u))) = _
    rw [P.tgt.naturality,Y.M.map.naturality,s.layer.base.naturality,bv,
      ← (S'.forget le_top).naturality,v.red]
  let i : B.Call := ⟨c.F,c.t,v,σ c.d⟩
  have hi : i.Available := hc
  let w : Y.Blink q i :=
    ⟨P.tgt.app u,P.sp.app z,by rw [P.base]; exact tx, bv, (P.tgt.naturality ..).symm,
      flash z _ _ _ ed pick base⟩
  let k : X.Blink p c := ⟨_,y,tx,bx,red,pick⟩
  erw [← b.view_eq vs hi he (funext g), w.view hi, k.view hc,
    LinearMap.smul_apply, LinearMap.smul_apply]
  exact congrArg ((-Real.log ‖c.t‖) • ·) (P.eval_fee (c.F.valEnv hc.scale) u (k.touch hc).hx d)
end Portico
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
