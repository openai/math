/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Berth
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Ramp
public import OAI.NumberTheory.RankCircuits.Pas.Motion.Skid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
set_option synthInstance.maxSize 4096

variable [PlaceAPI] {z : Archive} {s : Slot}


local notation "δ" => z.main.G.res (Q 1600)

namespace Igneous.Freeze.Torch
variable (T : Torch z)

lemma spray_mist (hs : z.main.Live s) {Y : (z.main.X s).Flag} (hy : Loft Y)
    {u v} (h : ((T.reef hs).spray Y.unitPt u v).val ≺ drip) :
    Mist δ (T.cold s (plain z u) • Y) (T.cold s (plain z v) • Y) := by
  apply Mist.of_d₁ (by trop) (by trop) (hy.move _) (hy.move _)
  rw [Flag.nd₁,unit_smul,unit_smul]
  change ((T.reef hs).act u Y.unitPt).d₁ ((T.reef hs).act v Y.unitPt) ≺ₐ[δ] 1
  rw [Reef.d₁_eq]
  rtrop only [h]

omit [PlaceAPI] in
lemma mast_const (s : Slot) (k : ℤˢ) :
    T.mast s (iconst _ k) = T.cold s (plain z (T.badge k)) := by
  change T.cold s (uniform (T.flag _)) = _
  congr 2
  standardize
  rfl


lemma slip_mast (hs : z.main.Live s) {Y : (z.main.X s).Flag} (hy : Linen (z.helm s) Y)
    (h : (T.reef hs).Banked T Y.unitPt) :
    Slip δ (T.mast s) Y := by
  intro k l hk hl
  have t := (T.trio hs).mast
  apply (hy.ramp.smul ((t.route hk).mul (t.route hl))).mist
    (hy.ramp.smul (t.route (hk.add hl))) (by rtrop)
  intro i
  have u : Jet (k i) := by trop only [hk i]
  have v : Jet (l i) := by trop only [hl i]
  have w : Jet (k i+l i) := by unfold Jet; push_cast; trop only [hk i,hl i]
  rw [show (k+l) i = k i+l i by standardize; rfl, mast_const,mast_const,mast_const]
  unfold badge
  rw [← T.cold_plain_mul hs (T.high.buoy u) (T.high.buoy v)]
  exact T.spray_mist hs hy.toLoft (h.badge_add u v w)


end Igneous.Freeze.Torch

namespace Assembly.Cab
variable (F : Cab z) {p : HParam}

lemma lamp_slip (hs : s.Good gS) (hp : NS p) :
    Slip δ (F.torch.mast s) (F.lamp s p) :=
  F.torch.slip_mast (by trop) (F.lamp_linen (by trop) hp)
    ((F.beacon hs).banked _ (p.ns_dome _ hp))

lemma lamp_skid (hs : s.Good gS) (hp : NS p) :
    Skid δ (z.helm s) (F.torch.gun s) (F.lamp s p) :=
  (F.torch.trio (by trop)).skid (F.lamp_linen (by trop) hp) (by rtrop) (F.lamp_slip hs hp)

lemma ready_glide {x : ℝˢ} (hx : x ≼ₐ[pasFuel] 1) :
    Ready F.air.home (tickMany (iconst _ x)) := by
  apply Ready.tick vol_volLong (.const ..)
  intro; rw [iconst_apply]; exact hx

lemma skid_glide (hs : s.Good gS) (hp : NS p)
    {x y w : ℝˢ} (hx : x ≼ₐ[pasFuel] 1) (hy : y ≼ₐ[pasFuel] 1)
    (hw : x+y-w ≺ₐ[Q 1000000] volLong*Pas.tick) :
    Mist δ (F.glide s x • F.move s y p) (F.move s w p) := by
  rw [move, ← mul_smul]
  exact (F.lamp_skid hs hp).glide_approx_add (F.ready_glide hx) (F.ready_glide hy)
    (F.ready_glide (by trop only [hx,hy,hw])) (by trop)
    (fun i => by simpa only [iconst_apply])


lemma lamp_compose {x y : ℝˢ}
    (hs : s.Good gS) (hp : NS p)
    (hx : x ≼ₐ[Q 20000000] 1) (hy : y ≼ₐ[Q 20000000] 1) :
    (F.glide s x • F.move s y p).nd (F.move s (x+y) p) ≺ₐ[z.main.G.res (Q 1300)] 1 :=
  (F.skid_glide hs hp (by trop) (by trop) (by trop)).mono (by rtrop)
