/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Incline
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Hot
public import OAI.NumberTheory.RankCircuits.Echo.Diagnostic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Stairs Square

namespace Skylight

variable {r : Aperture} {z : Station} {s : Slot}

@[trop_unfold] def spill (r : Aperture) (s : Slot) : ℝˢ := r.w/(s.t*r.p.log)
lemma spill_bound (h : r.Fits z s) : 0 ≤ spill r s ∧ spill r s ≤ 1 := by
  refine ⟨by trop, (div_le_one (by trop)).mpr ?_⟩
  trop

abbrev part (r : Aperture) (x : ℝˢ) := r.crop r.w (x*r.h)

variable {x y : ℝˢ}
lemma trim (h : r.OK z) (p : StairFrac x) : r.CanTrim z r.w (x*r.h) :=
  ⟨h,by trop,le_rfl,by trop,mul_le_of_le_one_left (by trop) p.2.le⟩

lemma depth (h : r.OK z) (p : StairFrac x) :
    (part r x).depth z = z.G.res x * r.depth z := by
  rw [(trim h p).crop_ok.depth, h.depth]
  exact Scale.res_mul (by trop) (by trop)

lemma thinner (h : r.Fits z s)
    (p : StairFrac x) (q : StairFrac y) (l : spill r s + y ≤ x) :
    (part r y).Fits z (s.thin x) := by
  refine ⟨(trim h.ok q).crop_ok,h.live.mono (s.thin_le x), ?_, ?_⟩
  · simpa [Aperture.Aligned,part,Aperture.crop,Slot.a,Slot.b] using h.aligned
  rw [s.thin_t p,show (s.thin x).b = s.b by simp [Slot.b]]
  change r.w + y*r.h*s.b ≤ x*s.t*r.p.log
  rw [mul_assoc y,mul_assoc x]
  apply le_trans _ (mul_le_mul_of_nonneg_right l (by trop))
  rw [add_mul,spill,div_mul_cancel₀ _ (by trop)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by trop) q.1.le)


def tail (z : Station) (r : Aperture) (x) :=
  (r.chamber z).rollIm ((part r x).depth z)

@[legal] lemma legal_tail : Legal (tail z) := by unfold tail part Aperture.crop; legal

def pennon (z : Station) (r : Aperture) := ramp (tail z r)

@[legal] lemma legal_pennon : Legal (pennon z) := by unfold pennon; legal


lemma ker (h : r.OK z) (p : StairFrac x) :
    (r.trim z r.w (x*r.h)).ker = tail z r x := (trim h p).trim_depth_ker

lemma spillway (h : r.Fits z s)
    (p : StairFrac x) (q : StairFrac y) (l : spill r s + y ≤ x) :
    (r.shutter z s).image (z.suffixY s r.p .canon x) ≤ tail z r y := by
  have k := trim h.ok q
  have f := (k.crop_fits h).shutter_resY (thinner h p q l) (s.thin_le x)
  rw [← ker h.ok q]
  exact move_ker ((k.trim_shutter h).trans f.symm)

def slope (h : r.OK z) : Slope (r.chamber z) where
  tail := tail z r
  legal := by legal
  nested _ _ p q l := by
    apply rollIm_anti
    rw [depth h p,depth h q]
    exact mul_le_mul_of_nonneg_right (by rtrop) (r.depth_nonneg z)
  fair {x} p := by
    have k := trim h p
    rw [← ker h p,ker_dim k.trim_surj,k.crop_ok.dim,h.dim]
    change _ - z.G.res (x*r.h*(r.w*r.mass)) = _
    rw [mul_assoc x,Scale.res_mul (show z.G.Mod x by trop) (by trop [h.mass])]
    ring

lemma via (h : r.OK z) (f : r.chamber z ⟶ₕ r.chamber z) :
    (pennon z r).Via f (pennon z r) :=
  (slope h).via (slope h) (fun x _ => by
    show f.image ((r.chamber z).rollIm _) ≤ _
    rw [Hom.image_rollIm]
    exact Sub.roll_le_rollIm ..)


lemma rolled (h : r.OK z) (t : ℝˢ) :
    ∃ a, (pennon z r).cut t = (r.chamber z).rollIm a :=
  (slope h).follows.all (fun U => ∃ a, U = (r.chamber z).rollIm a)
    ⟨0,by simp⟩ ⟨_,h.free.kill.symm⟩ (fun _ _ => ⟨_,rfl⟩) _

lemma suffix (h : r.OK z) {m : Scale} {a : ℝˢ} (p : 0 ≤ a) (d : m.Mod a) (e : z.G.Mod a) :
    Prism.Suffix m r ((pennon z r).scale a e) := by
  change Prism.Suffix m r ((slope h).flag.scale a e)
  refine ⟨((slope h).box.fits (by trop)).scale d, ?_, fun t => ?_⟩
  · rw [Flag.ntr_eq,Flag.tr_scale _ _ _, (slope h).fairFlag.tr]
    rtrop
  rcases p.eq_or_lt with rfl|p
  · rw [Flag.scale_zero,Flag.cut_zero]
    split
    · exact ⟨0,by simp⟩
    · exact ⟨_,h.free.kill.symm⟩
  rw [Flag.cut_scale p]
  exact rolled h _

end Skylight
end OAI.NumberTheory.RankCircuits.Collision
