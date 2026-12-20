/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Resonance
public import OAI.NumberTheory.RankCircuits.VF.Source
public import OAI.NumberTheory.RankCircuits.VF.DigitEy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Dawn
open NSA HX Growth
set_option synthInstance.maxSize 4096


open ScaleSeq Square HX.Obj Igneous Aperture

variable [PlaceAPI]
variable {z : Archive} {o : Output z} (d : Dawn o)
variable {k : SQ.Setup z.main} {m : Scale} {s : Slot} {r : Aperture}
include d

/-- Aperture comparison via ey. Cf. Por/Shutters, VF/Match. -/
theorem aperture_match (i : Inspection z r.p r.h)
    (f : r.Fits z.main s) (hs : s.Good gS) (w : Regular r.w) (u) :
    (r.φ z.main s (o.Y s)).cut u ≡ₐ[gS] (r.plate z.main (o.K r.w)).cut u := by
  have a := Seen.congr (r.shutter z.main s) (d.ey_at i hs u)
  have b := Seen.congr (r.panel z.main) (d.cut_reel i w (i.pay hs).sized f.ww u)
  have k (U : (r.chamber z.main).Sub) : seen i.r U = U := by
    change _ ⊔ (r.chamber z.main).rollIm (z.main.G.res r.h) = U
    rw [←f.ok.depth, f.ok.free.kill, sup_bot_eq]
  rw [k,k,← Hom.image_comp] at a b
  rw [f.shutter_ey f.wide f.ww] at a
  rw [f.cut_φ, f.ok.cut_plate]
  exact a.symm.trans b


theorem backdrop [SQ.Soundness] (post : Post z k)
    (cap : amplitude ≤ m.v) (mg : m ≤ gS) :
    k.Backdrop m (o.K k.len) o.Y where
  box := (d.boxK _).mono cap
  boxes _ := (d.boxY _).mono cap
  portrait hs := d.post_portrait post hs
  restriction hs hu le := by
    replace hs := good_pin (post.good hs)
    apply Obj.Flag.ext
    intro
    rw [z.main.cut_arcFlags (live_pin z hs) le,d.res hs (good_pin (post.good hu)) le]
  compat {r s t} a hs ht fs ft u := by
    have i : Inspection z r.p r.h := ⟨a.ok.has,by trop only [a,mg],by trop only [a],by trop only [a,mg]⟩
    have w : Regular r.w := by trop only [a,mg]
    exact ((d.aperture_match i fs (post.good hs) w u).trans
      (d.aperture_match i ft (post.good ht) w u).symm).weaken_eye mg


theorem pilot [SQ.Tight] (post : Post z k)
    {w} (hw : Regular w) (le : w ≤ 2*k.W.v) :
    k.Pilot w (o.K k.len) (o.K w) where
  fixed := d.fixedFlag post
  paid := d.post_debt post
  fits := (d.boxK _).fits post.amp
  cut u := (d.post_source post hw le u).symm.weaken_eye (by trop only)

end OAI.NumberTheory.RankCircuits.VF.Dawn

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth HX HX.Obj Square Igneous SQ
set_option synthInstance.maxSize 4096

variable [PlaceAPI]

def SectionFloor (z : Archive) (m : Scale) (ε lam : ℝˢ)
    (o : Output z) (Y : z.torque.space.Flag) : Prop :=
  ∀ w, Regular w → ∀ F : (z.main.V w).Flag, F.box (20*m.v) →
    Eng.prox z.torque lam (o.K z.torque.len) Y ≤ₐ[m.v]
      (sectionCost z w F).val + lam * (F.nd (o.K w)).val ^ 2 / 2 + ε ^ 3

variable {z : Archive} {o : Output z} {Y : z.torque.space.Flag}
variable {m : Scale} {ε lam : ℝˢ}

theorem SectionFloor.prox (p : SectionFloor z m ε lam o Y) :
    Eng.Prox z.torque m ε lam (o.K z.torque.len) Y :=
  fun Z box _ => p _ (torquePost z).len Z box

theorem SectionFloor.litFrom [SQ.Tight] (p : SectionFloor z m ε lam o Y)
    (d : Dawn o) (mg : m ≤ gS) (small : ε ≼ 1)
    (nn : 0 ≤ lam) (lim : lam ≼ 1) :
    z.torque.LitFrom m ε lam (o.K z.torque.len) Y := by
  refine ⟨nn,lim, fun w wp le rw => ?_⟩
  have reg : Regular w := by trop
  exact ⟨_,d.pilot (torquePost z) reg (by trop),p _ reg⟩

end OAI.NumberTheory.RankCircuits.VF
