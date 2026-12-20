/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.WFlags.Lift
public import OAI.NumberTheory.RankCircuits.Echo.Backlight
public import OAI.NumberTheory.RankCircuits.Echo.Proportion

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


/-- Chamber or slot with appreciable dimension. -/
@[trop_unfold] def _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Spacious {G : Scale} {κC : HX.Sig G} {C : HX G κC}
    (V : C.Obj) (m : Scale) :=
  m.Mod V.dim.val ∧ ¬ m.Tiny V.dim.val ∧ V.volumeUnit = V.dim

theorem Solid.spacious (a : r.Solid z m) (h : m ≤ z.u) :
    (r.chamber z).Spacious m := by
  refine ⟨?_,?_,Obj.volumeUnit_eq _ ?_⟩ <;> rw [a.ok.dim] <;> xrtrop [a.ok.mass]

theorem Fits.φFits (f : r.Fits z s) {X} (x : X.Fits m) :
    (r.φ z s X).Fits m := by rw [f.φ_eq]; exact x.map _

namespace Backlit

variable (b : r.Backlit z m s)
include b

theorem tr {X} (x : X.Fits m) :
    (r.φ z s X).tr =ₐ[z.G.res m.v] r.depth z * X.tr := by
  rw [b.fits.φ_eq]
  layer t
  rw [← b.fits.φMap.map_zero,CutMap.cut_map,CutMap.cut_map]
  by_cases h : m.Mod t
  · right
    rw [mul_sub]
    change (r.φCut z s (X.cut t)).dim - (r.φCut z s ((0 : (z.X s).Flag).cut t)).dim =ₐ[_] _ ∧ _
    xrtrop only [b.φCut_dim (X.cut t),b.φCut_dim ((0 : (z.X s).Flag).cut t),h,b]
  · left
    rw [x.far h]; ring


theorem slot (a : r.Solid z m) : (z.X s).Spacious m := by
  refine ⟨?_,?_,Obj.volumeUnit_eq _ ?_⟩ <;>
    rw [z.dim_X b.fits.live] <;> xrtrop only [a,b,a.ok.mass]

theorem tr_rate (v : (z.X s).Spacious m) {X} (x : X.Fits m) :
    (r.φ z s X).tr =ₐ[z.G.res m.v] (r.chamber z).dim * X.ntr := by
  have e : X.tr = (z.X s).dim * X.ntr := by
    rw [Flag.ntr_eq,←v.2.2,mul_div_cancel₀ _ (z.X s).volumeUnit_pos.ne']
  xrtrop only [b.tr x,b.dim,e,x.ntr,b.2.1]

theorem ntr (a : r.Solid z m) {X} (x : X.Fits m) :
    (r.φ z s X).ntr =ₐ[z.G.res m.v] X.ntr := by
  have v := a.spacious b.2.1
  rw [Flag.ntr_eq,v.2.2]
  xrtrop only [b.tr_rate (b.slot a) x,v,b.2.1]


end Backlit

theorem Fits.φ_nd (f : r.Fits z s) (X Y) :
    (r.φ z s X).nd (r.φ z s Y) ^ 2 ≤
      (r.depth z * (z.X s).volumeUnit / (r.chamber z).volumeUnit) * X.nd Y ^ 2 := by
  have p := (r.chamber z).volumeUnit_pos
  have q := (z.X s).volumeUnit_pos
  have d : 0 ≤ r.depth z := by rw [f.ok.depth]; xrtrop only [f.ok]
  have h (X Y t) :
      (r.φ z s X).nowe (r.φ z s Y) t ≤
        (r.depth z * (z.X s).volumeUnit / (r.chamber z).volumeUnit) * X.nowe Y t := by
    rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,
        f.φ_eq, ←CutMap.map_shift, ←f.φ_eq]
    rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ q.ne']
    exact div_le_div_of_nonneg_right (f.φ_over ..) p.le
  exact Arena.Pt.d_sq_le_of_owe_le_mul _ _ _ _ (by positivity)
    (fun _ _ => h ..) (fun _ _ => h ..)


theorem Backlit.nd (b : r.Backlit z m s) (a : r.Solid z m)
    {X Y} (x : X.Fits m) (y : Y.Fits m) :
    (r.φ z s X).nd (r.φ z s Y) ≤ₐ[z.G.res m.v] X.nd Y := by
  have g := b.2.1
  have v := a.spacious g
  have p := b.fits.φ_nd X Y
  rw [v.2.2,(b.slot a).2.2] at p
  have i : r.depth z * (z.X s).dim / (r.chamber z).dim =ₐ[z.G.res m.v] 1 := by
    xrtrop only [g,v,b.dim]
  have j : (r.φ z s X).nd (r.φ z s Y) ^ 2 ≤ₐ[z.G.res m.v] X.nd Y ^ 2 := by
    xrtrop only [p,g,i,x.nd y]
  xtrop only [j,X.nd_nonneg Y]

end Aperture
end OAI.NumberTheory.RankCircuits.Square
