/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Rebase
public import OAI.NumberTheory.RankCircuits.Lens.HSlice
public import OAI.NumberTheory.RankCircuits.Weave.ArcMass
public import OAI.NumberTheory.RankCircuits.Weave.Density

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj

variable (z : Station)
variable {g : Scale} {s l r : Slot}

/-- Horizontal length is independent of the radial stage slot. -/
theorem hl_widen (hs : z.Live s) (w : s.Warm g z.G) (h : l.RadSub s) (U) :
    ((z.rad s).hl s ((z.widen s l).image U)).val =ₐ[g.v]
        ((z.rad l).hl l U).val := by
  have hl := hs.mono h.le
  have wl : l.Warm g z.G := ⟨h.mod w.1,w.2⟩
  have p := z.rad_sized hl
  have px : (z.rad l).On s.a s.b :=
    ⟨p.legal,p.comp,p.of_le h.1,p.of_ge h.2.1⟩
  rw [px.hl_injection ((z.rad_sized hs).toOn) (z.widen_inj hs h) (z.widen_rad hs h)]
  have m : g.Mod (z.X l).dim := by rtrop [z.dim_X hl]
  exact px.hl_rebase p.toOn w wl (by rtrop [U.dim_nonneg,U.dim_le])

theorem hl_res (hs : z.Live s) (w : s.Warm g z.G) (h : l.RadSub s) (U) :
    ((z.rad s).hl s (((z.rad s).slice l.a l.b).image U)).val =ₐ[g.v]
      ((z.rad l).hl l ((z.res s l).image U)).val := by
  rw [←z.widen_res hs h, Hom.image_comp]
  exact z.hl_widen hs w h _

/-- The horizontal gain on splitting. -/
def splitGain (s l r : Slot) (U : (z.X s).Sub) :=
  (z.rad l).hl l ((z.res s l).image U) +
  (z.rad r).hl r ((z.res s r).image U) - (z.rad s).hl s U

variable (hs : z.Live s) (w : s.Warm g z.G) (p : s.Sisters l r)
include hs w p

theorem splitGain_bounds (U : (z.X s).Sub) :
    (0 : ℝˢ) ≤ₐ[g.v] (z.splitGain s l r U).val ∧
    (z.splitGain s l r U).val ≤ₐ[g.v]
       (s.hrate z.G * ((z.rad s l.b).image U).leak U).val := by
  have al := z.hl_res hs w p.left U
  have ar := z.hl_res hs w p.right U
  rw [(z.sisters_slice hs p).1] at al
  rw [(z.sisters_slice hs p).2] at ar
  have t := z.rad_sized hs
  have h := t.hl_gain w.inRange (t.proj l.b) (fun _ => t.comm ..) U
  rw [w.inRange.hrate]
  have num : 0 ≤ z.G.res s.b⁻¹ := by rtrop
  unfold splitGain
  rtrop only [al,ar,h,num,Sub.leak_nonneg ((z.rad s l.b).image U) U]

theorem splitGain_zero_cut (t) :
    (z.splitGain s l r ((0 : (z.X s).Flag).cut t)).val =ₐ[g.v] (0 : ℝˢ) := by
  have e := z.splitGain_bounds hs w p ((0 : (z.X s).Flag).cut t)
  have : (((z.rad s l.b).image ((0 : (z.X s).Flag).cut t)).leak ((0 : (z.X s).Flag).cut t)) = 0 := by
    rw [Flag.cut_zero]; split <;> simp
  rw [this, mul_zero] at e
  rtrop

omit p w in
private theorem weave_tr_density (X : (z.X s).Flag) (t) :
    z.weftRate s * (((z.weave s X).cut t).dim - ((0 : (z.weft s).Flag).cut t).dim) =
      (z.rad s).hl s (X.cut t) - (z.rad s).hl s ((0 : (z.X s).Flag).cut t) := by
  have e : (0 : (z.weft s).Flag) = z.weave s 0 := (z.weaver s).map_zero.symm
  rw [e,z.cut_weave,z.cut_weave,mul_sub,z.weaver_dim hs,z.weaver_dim hs]

omit p w in
private theorem res_zero (h : l ≤ s) (t) :
    ((0 : (z.X l).Flag).cut t) = (z.res s l).image ((0 : (z.X s).Flag).cut t) := by
  simp only [Flag.cut_zero]
  split <;> simp [(z.res_surj hs h).range]

theorem weave_tr_sisters_signed (X : (z.X s).Flag) (x : X.Fits g) (c : z.G.R) (hc : c = 1 ∨ c = -1) :
    c * (z.weftRate l * (z.weave l (z.arcFlags s l X)).tr +
         z.weftRate r * (z.weave r (z.arcFlags s r X)).tr -
         z.weftRate s * (z.weave s X).tr)
    ≤ₐ[z.G.res g.v] s.hrate z.G * X.leak (z.rad s l.b) X := by
  layer t
  rw [weave_tr_density z (hs.mono p.left.le),weave_tr_density z (hs.mono p.right.le),
      weave_tr_density z hs, z.cut_arcFlags hs p.left.le,z.cut_arcFlags hs p.right.le,
      res_zero z hs p.left.le,res_zero z hs p.right.le]
  by_cases m : g.Mod t
  · right; refine ⟨?_,by rtrop⟩
    have b := z.splitGain_bounds hs w p (X.cut t)
    have n := z.splitGain_zero_cut hs w p t
    rw [show ∀ a b c d e f : z.G.R, a-b + (c-d) - (e-f) = a+c-e - (b+d-f) by intros; ring]
    rw [←splitGain, ←splitGain]
    rcases hc with rfl|rfl
    · rw [one_mul]; rtrop only [b,n,w]
    · rw [neg_one_mul]; rtrop only [b,n,w]
  left
  obtain ⟨a,n,d⟩ := x
  have e : X.cut t = (0 : (z.X s).Flag).cut t := by
    rw [Flag.cut_zero]
    split
    · exact d.1 (by trop)
    · exact d.2 (by trop)
  simp only [e,sub_self,add_zero,mul_zero]
  exact mul_nonneg (s.hrate_nonneg _) (Sub.leak_nonneg ..)

theorem weave_tr_sisters {X : (z.X s).Flag} (x : (z.rad s).Pieced g X) (hx : X.Fits g) :
    (z.weftRate l * (z.weave l (z.arcFlags s l X)).tr).val +
    (z.weftRate r * (z.weave r (z.arcFlags s r X)).tr).val
    =ₐ[g.v] (z.weftRate s * (z.weave s X).tr).val := by
  have u := z.weave_tr_sisters_signed hs w p X hx _ (.inl rfl)
  have v := z.weave_tr_sisters_signed hs w p X hx _ (.inr rfl)
  rw [one_mul] at u; rw [neg_one_mul] at v
  have m : g.Mod (s.hrate z.G) := by rtrop only [w]
  rtrop only [w,m,u,v,x l.b]

end Station
end OAI.NumberTheory.RankCircuits.Square
