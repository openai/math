/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Ski
public import OAI.NumberTheory.RankCircuits.Assembly.ExchangeCost

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


omit [PlaceAPI] in
private theorem ski_relative_core {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {c : Curve C H t}
    {V : C.Obj} {V' W' : HPrime → H.Obj} [C.Compact] [c.Graded]
    (a : c.Bundle V V') (b : c.Bundle V W')
    {Y A : V.Flag} {k : ℝˢ} {g : Scale} (l : g ≤ t.h)
    (kp : 0 < k) (km : g.Mod k)
    (y : Y.Fits g) (n : A.Nudged Y k)
    {e} (p : a.pole b (Hom.id V) + b.pole a (Hom.id V) ≤ₐ[G.res g.v] e) :
    b.dg A - b.dg Y - (a.dg A - a.dg Y) ≤ₐ[G.res g.v] G.res k * e := by
  have h := a.dg_relative b (y.up l) n (.refl _) kp (km.mono l)
  rw [Iso.move_refl,Iso.move_refl] at h
  refine AlmostLE.trans ?_ (p.mul_left_nonneg (by rtrop only [kp,km,l,t.gaps])
    (by rtrop only [km,l,t.gaps]))
  rw [Iso.symm_refl,Iso.hom_refl] at h
  trop -triggers only [h, show G.res g.v ≼ₐ[G.res t.h.v] 1 by rtrop only [l,t.gaps]]

open ScaleSeq St SQ

local notation "D" => z.main.G.res deskScale.v
variable {s : Slot} (hs : s.Good deskScale)
local notation "sec" => z.main.sec s.mu
local notation "raw" => z.main.slot s 0 z.torque.base
local notation "body" => z.torque.body s 0

namespace Cab

include hs


local notation "id₁" => Hom.id (z.main.X s)
local notation "toll" => z.main.G.res (z.torque.tax s)

lemma ski_pole :
    (sec).pole (raw) (id₁) + (raw).pole (sec) (id₁) ≤ₐ[D] 2 * toll := by
  have i : s.Mod z.main.u := by trop only [hs]
  have a := (z.torque.sec_base i).pole.trans (.of_le (z.torque.vol_tax s))
  have b := (z.torque.base_sec i).pole
  have u := a.add b
  change ((sec).pole (raw) (id₁)).val + ((raw).pole (sec) (id₁)).val ≤ₐ[_] _ at u
  have m : z.main.G.Mod (z.torque.tax s) := by trop only [hs]
  rtrop only [u,m]

variable {k : ℝˢ} (kp : 0 < k) (km : deskScale.Mod k)
include kp km

lemma ski_delta (Y A : (z.main.X s).Flag) (y : Y.Fits deskScale) (n : A.Nudged Y k) :
    (raw).dg A - (raw).dg Y - ((sec).dg A - (sec).dg Y) ≤ₐ[D]
      z.main.G.res k * (2*toll) := by
  exact ski_relative_core (sec) (raw) (by trop only) kp km y n (ski_pole hs)


variable [Passage] [PassagePlus] {o : Output z}

lemma ski_transfer (h : Dawn o) (A : (z.main.X s).Flag) (n : A.Nudged (o.K s.mu) k)
    (m : deskScale.Mod ((body).dg A).val) :
    (body).dg A - (body).dg (o.K s.mu) - ((sec).dg A - (sec).dg (o.K s.mu)) ≤ₐ[D]
      z.main.G.res k * (2*toll) := by
  have y : (o.K s.mu).Fits deskScale := (h.boxK _).fits (by trop only)
  refine AlmostLE.trans ?_ (ski_delta hs kp km _ _ y n)
  have b : A.Fits deskScale := (n.box (h.boxK _)).fits (by trop only [km])
  trop -triggers only [ski_le hs A b m,ski_eq hs h]
