/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Base
public import OAI.NumberTheory.RankCircuits.Freeze.PadLadder

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
set_option synthInstance.maxSize 4096

variable [PlaceAPI] {z : Archive} {s : Slot}


namespace Igneous.Freeze.Torch
variable (T : Torch z)

omit [PlaceAPI] in
lemma route_plain {v : Vibe z} (hs : z.main.Live s) (hv : Safe (uniform v)) :
    Route (z.helm s) (T.cold s (uniform v))
      (fun i => T.cold s (plain z (v i))) := by
  have a (d) : Safe (uniform (icomp v d)) := by
    intro σ i
    rw [uniform_apply,icomp_apply]
    simpa only [uniform_apply] using hv σ (d i)
  refine route_of_fits v (fun w => T.cold s (uniform w)) (by legal) fun d e P hp h => ?_
  exact (T.rigged hs).fits (by trop only [hp]) (a d) (a e)
    (fun i j hij σ => by rw [uniform_apply,uniform_apply,h i j hij])


lemma pad_mist (hs : z.main.Live s) {Y : (z.main.X s).Flag} (hy : Linen (z.helm s) Y)
    (h : (T.reef hs).Banked T Y.unitPt) {k} (hk : LoadsRaw k) (t) :
    Mist (z.main.G.res (Q 1600)) (T.cold s (uniform (T.flagWith k t)) • Y)
      ((T.cold s (uniform (T.flag k)) * T.cold s (uniform (flashPad t))) • Y) := by
  have r := hy.ramp
  apply (r.smul (T.route_plain hs (T.flagWith_safe hk.tunable t))).mist
    (r.smul ((T.route_plain hs (hk.safe_flag T)).mul (T.route_plain hs (flashPad_safe t)))) (by rtrop)
  intro i
  have j : Jet (k i) := by trop only [hk i]
  have m : Buoy (T.badge (k i)) := T.high.buoy j
  rw [T.flagWith_badge,T.flag_badge,flashPad_apply,← T.cold_plain_mul hs m (pixelChip_buoy _)]
  exact T.spray_mist hs hy.toLoft (h.badge_pad j _)

end Igneous.Freeze.Torch


namespace Assembly.Cab.Boiler
variable {p : HPrime} {X : z.main.H.Obj} {F : Cab z} {K : Deck z p X} (B : Boiler F K)
local notation "T" => F.torch

lemma pad_mist {k} (hk : LoadsRaw k) (t) :
    Mist (z.main.G.res (Q 1600)) (K.wind T (uniform (F.torch.flagWith k t)) • B.steam)
      ((K.mast T k * K.wind T (uniform (flashPad t))) • B.steam) := by
  have m := B.lift_mist (Caravan.wind T (F.torch.flagWith_safe hk.tunable t))
    ((Caravan.mast T hk).mul (Caravan.wind T (flashPad_safe t)))
  exact m (F.torch.pad_mist B.d.slot (F.lamp_linen (by trop only [B.good]) B.ns)
    ((F.beacon B.good).banked _ (B.q.ns_dome _ B.ns)) hk t)
