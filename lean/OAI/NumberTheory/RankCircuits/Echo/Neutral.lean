/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Afterimage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture
open HX.Obj

variable {z : Station} {m : Scale} {r : Aperture} {s : Slot}

/-- Cf. moment_kernel in Collision/Speaker; depth trimming identifies
both sides, not just a rolled image estimate. -/
theorem CanTrim.moment {t} (u : r.CanTrim z r.w t) (f : r.Fits z s) (X) :
    let a := r.crop r.w t
    (r.φ z s X).moment ((r.chamber z).rollIm (a.depth z)) =
      (r.φ z s X).tr - (a.φ z s X).tr := by
  dsimp only
  rw [←u.trim_depth_ker]
  rw [f.φ_eq,(u.crop_fits f).φ_eq, Flag.moment]
  have k (V) :
      ((r.trim z r.w t).ker ⊓ f.φMap V).dim =
        (f.φMap V).dim - ((u.crop_fits f).φMap V).dim := by
    have e : (r.trim z r.w t).image (f.φMap V) = (u.crop_fits f).φMap V :=
      u.trim_φCut f V
    rw [inf_comm,←e,eq_sub_iff_add_eq]
    exact Hom.dim_inf_ker_add_image ..
  layer c
  rw [←f.φMap.map_zero,←(u.crop_fits f).φMap.map_zero]
  simp only [CutMap.cut_map,k]; ring


namespace Backlit

variable (b : r.Backlit z m s) (a : r.Solid z m)
include b a

theorem moment {X} (x : X.Fits m) (e) :
    (r.φ z s X).moment ((r.chamber z).rollIm e) =ₐ[z.G.res m.v]
      ((r.chamber z).rollIm e).dim * X.ntr := by
  have tr := b.tr_rate (b.slot a) x
  rcases le_or_gt e 0 with l|p
  · have h := (r.chamber z).rollIm_anti l
    rw [Obj.rollIm_zero] at h
    rw [top_unique h,Flag.moment_top,Sub.dim_top]
    exact tr
  rcases le_or_gt (r.depth z) e with l|q
  · have h := (r.chamber z).rollIm_anti l
    rw [a.ok.free.kill] at h
    rw [bot_unique h,Flag.moment_bot,Sub.dim_bot,zero_mul]
    trop only
  rw [a.ok.depth] at q
  have lo : 0 ≤ e.val := by xrtrop only [p]
  have hi : e.val ≤ r.h := by xrtrop only [a.ok,q]
  have c : r.CanTrim z r.w e.val := ⟨a.ok,by trop only [a.ok,lo,hi]⟩
  have d : (r.crop r.w e.val).depth z = e := by
    rw [c.crop_ok.depth]
    change z.G.res e.val = e; simp
  have t := (b.crop lo hi).tr_rate (b.slot a) x
  rw [←d,c.moment b.fits, ←c.trim_depth_ker]
  have k := (r.trim z r.w e.val).dim_ker_add_range
  rw [c.trim_surj.range,Sub.dim_top,←eq_sub_iff_add_eq] at k
  rw [k,sub_mul]
  trop only [tr,t]


/-- Neutrality: a centered suffix flag is perpendicular (in the pairing)
to every image from a backlighting slot. -/
theorem neutral {X P} (x : X.Fits m) (p : Prism.Suffix m r P) :
    P.npair (r.φ z s X) =ₐ[z.G.res m.v] 0 := by
  have h : P.pair (r.φ z s X) =ₐ[z.G.res m.v] P.tr * X.ntr := by
    rw [Flag.pair]
    layer t
    by_cases u : m.Mod t
    · right
      obtain ⟨e,i⟩ := p.2.2 t
      rw [i,sub_mul,Flag.cut_zero]
      refine ⟨?_, by xrtrop only [u,b.2.1]⟩
      split
      · rw [Flag.moment_top,Sub.dim_top]
        trop only [b.moment a x e,b.tr_rate (b.slot a) x]
      · rw [Flag.moment_bot,Sub.dim_bot,zero_mul,sub_zero,sub_zero]
        exact b.moment a x e
    left
    rw [p.1.far u]; ring
  rw [Flag.npair_eq]
  have i := p.2.1
  rw [Flag.ntr_eq] at i
  xrtrop only [h,i,x.ntr,a.spacious b.2.1,b.2.1]

end Backlit
end Aperture
end OAI.NumberTheory.RankCircuits.Square
