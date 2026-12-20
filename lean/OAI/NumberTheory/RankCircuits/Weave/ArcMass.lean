/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.TrailMass
public import OAI.NumberTheory.RankCircuits.Weave.ArcPair

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
variable {s l r : Slot} {g : Scale}

theorem arcFlags_sup (hs : z.Live s) (hl : l ≤ s) (X Y) :
    z.arcFlags s l (X ⊔ Y) = z.arcFlags s l X ⊔ z.arcFlags s l Y := by
  ext1; simp [z.cut_arcFlags hs hl,Hom.image_sup]

theorem arcFlags_shift (hs : z.Live s) (hl : l ≤ s) (X a ma) :
    z.arcFlags s l (X.shift a ma) = (z.arcFlags s l X).shift a ma := by
  rw [z.arcFlags_eq hs hl,CutMap.map_shift]

theorem fits_arcFlags (hs : z.Live s) (hl : l ≤ s) {X : (z.X s).Flag} (hx : X.Fits g) :
    (z.arcFlags s l X).Fits g := by
  rw [z.arcFlags_eq hs hl]; exact hx.map _


theorem sisters_slice (hs : z.Live s) (p : s.Sisters l r) :
    (z.rad s).slice l.a l.b = z.rad s l.b ∧
      (z.rad s).slice r.a r.b = Hom.id _ - z.rad s l.b := by
  rw [p.1,(z.rad_sized hs).slice_left, RadialView.slice,p.2.2.1,(z.rad_sized hs).right,p.2.1]
  exact ⟨rfl,rfl⟩

theorem dim_image_res (hs : z.Live s) (sub : l.RadSub s) (U) :
    ((z.res s l).image U).dim = (((z.rad s).slice l.a l.b).image U).dim := by
  rw [←z.widen_res hs sub,Hom.image_comp,(z.widen_inj hs sub).dim_image]

theorem sisters_dim (hs : z.Live s) (p : s.Sisters l r) (U) :
    ((z.res s l).image U).dim + ((z.res s r).image U).dim =
      U.dim + ((z.rad s l.b).image U).leak U := by
  rw [z.dim_image_res hs p.left,z.dim_image_res hs p.right,
      (z.sisters_slice hs p).1,(z.sisters_slice hs p).2,
      ((z.rad_sized hs).proj _).leak]
  ring

theorem sisters_tr (hs : z.Live s) (p : s.Sisters l r) (X) :
    (z.arcFlags s l X).tr + (z.arcFlags s r X).tr = X.tr + X.leak (z.rad s l.b) X := by
  layer t
  rw [z.cut_arcFlags hs p.left.le,z.cut_arcFlags hs p.right.le]
  have whole := z.sisters_dim hs p ⊤
  simp [ (z.res_surj hs p.left.le).range,(z.res_surj hs p.right.le).range] at whole
  have cell := z.sisters_dim hs p (X.cut t)
  simp only [Obj.Flag.cut_zero]
  split <;> simp <;> linarith

variable {X Y : (z.X s).Flag} (hs : z.Live s)
include hs

theorem radMass_tr (x : (z.rad s).Pieced g X) :
    s.RadMass g (fun v => (z.arcFlags s v X).tr) where
  legal := by legal
  sisters {m l r} sub p := by
    have e := z.sisters_tr (hs.mono sub.le) p (z.arcFlags s m X)
    rw [z.arcFlags_arcFlags hs sub.le p.left.le,
        z.arcFlags_arcFlags hs sub.le p.right.le] at e
    rtrop only [e,z.pieced_arcFlags hs sub.le x l.b]

theorem radMass_over (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y) :
    s.RadMass g (fun v => (z.arcFlags s v X).over (z.arcFlags s v Y)) := by
  refine ((z.radMass_tr hs (x.sup y)).sub (z.radMass_tr hs y)).congr ?_
  intro v sub
  rw [Obj.Flag.over_eq,z.arcFlags_sup hs sub.le]
  trop

theorem radMass_d₁ (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y) :
    s.RadMass g (fun v => (z.arcFlags s v X).d₁ (z.arcFlags s v Y)) :=
  (z.radMass_over hs x y).add (z.radMass_over hs y x)

theorem radMass_owe (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y) (t : z.G.R) :
    s.RadMass g (fun v => (z.arcFlags s v X).owe (z.arcFlags s v Y) t) := by
  refine (z.radMass_over hs (x.shift t t.mod) y).congr ?_
  intro v sub
  rw [Obj.Flag.owe_eq_val,z.arcFlags_shift hs sub.le]
  trop

theorem radMass_tail_sq (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y)
    (hx : X.Fits g) (hy : Y.Fits g) {t : z.G.R} (mt : g.Mod t) :
    s.RadMass g (fun v => ((z.arcFlags s v X).tail (z.arcFlags s v Y) t)^2) :=
  Slot.RadMass.of_trail
    (fun _ sub => Trailing.trail_tail (z.fits_arcFlags hs sub.le hx)
                                       (z.fits_arcFlags hs sub.le hy))
    (fun _ _ => z.radMass_owe hs x y _) mt

theorem radMass_d_sq (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y)
    (hx : X.Fits g) (hy : Y.Fits g) :
    s.RadMass g (fun v => ((z.arcFlags s v X).d (z.arcFlags s v Y))^2) :=
  Slot.RadMass.of_trails
    (fun _ sub => Trailing.trails_d (z.fits_arcFlags hs sub.le hx)
                                     (z.fits_arcFlags hs sub.le hy))
    (fun t _ => (z.radMass_owe hs x y t).add (z.radMass_owe hs y x t))

theorem d₁_arcFlags_sum {I : NSA.Obj} [Testable I] [z.G.Small I]
    (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y)
    (v : I → Slot)
    (small : g.Mod (hcard I))
    (sub : ∀ i, (v i).RadSub s)
    (disj : ∀ i j, i ≠ j → (v i).Apart (v j))
    (lv : Legal v := by legal) :
    (Scale.sum (fun i => (z.arcFlags s (v i) X).d₁ (z.arcFlags s (v i) Y))).val ≤ₐ[g.v] (X.d₁ Y).val := by
  simpa only [z.arcFlags_self hs] using (z.radMass_d₁ hs x y).sum_le
    (fun t _ => by rtrop only [(z.arcFlags s t X).d₁_nonneg (z.arcFlags s t Y)])
    v small sub disj

end Station
end OAI.NumberTheory.RankCircuits.Square
