/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VL
public import OAI.NumberTheory.RankCircuits.Lens.PaintVL
public import OAI.NumberTheory.RankCircuits.Weave.Metric
public import OAI.NumberTheory.RankCircuits.Echo.Afterimage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture
open HX.Obj

variable {z : Station} {m : Scale} {r : Aperture} {s : Slot}


namespace Fits

variable (h : r.Fits z s)
include h

theorem kernel_leak (U V : (z.X s).Sub) :
    let R := z.paint s r.p .canon
    let K := (z.powY s r.p .canon (z.step r.p r.w)).range
    (r.φCut z s U).leak (r.φCut z s V) ≤ (R (U ⊔ V)).leak K - (R V).leak K := by
  intro R K
  have i : R U ⊔ R V ≤ R (U ⊔ V) :=
    sup_le ((z.barModel _ h.ok.has _).mono le_sup_left)
      ((z.barModel _ h.ok.has _).mono le_sup_right)
  rw [φCut,φCut,Hom.leak_image,Hom.preimage_image,h.shutter_ker h.ok.step,sup_comm]
  apply le_sub_iff_add_le.mpr
  apply le_trans _ (Sub.leak_mono_left i K)
  rw [Sub.sup_leak]
  exact add_le_add_left (Sub.leak_anti_right _ (sup_le_sup_left le_sup_left _)) _

variable (a : r.Solid z m) (g : m ≤ z.u) (d : s.Good m)
include a g d

theorem fee {U : (z.X s).Sub} (u : z.Stable s m U) :
    (z.paint s r.p .canon U).leak (z.powY s r.p .canon (z.step r.p r.w)).range
      =ₐ[z.G.res m.v] z.G.res r.w * (z.rad s).hl s U := by
  have v := z.vlModel h.live h.ok.has z.valid_canon
  have j : m.Mod U.dim.val := by xrtrop only [U.dim_nonneg,U.dim_le,z.dim_X h.live,d,g]
  have i : m.Mod (z.fare r.p (z.step r.p r.w)) := by xtrop only [h.ok.step,a,g]

  have e : z.G.res r.w = z.G.res (z.fare r.p (z.step r.p r.w)) := by
    xrtrop only [a,h.ok.step,g]
  rw [e]
  xrtrop only [g,v.fee_stable (by xtrop only [g]) (by xtrop only [d])
    (by unfold Mode.flag; split <;> xtrop only [a,d]) i j u]

theorem weave_leak {U V} (u : z.Stable s m U) (v : z.Stable s m V) :
    (r.φCut z s U).leak (r.φCut z s V)
      ≤ₐ[z.G.res m.v] (z.G.res r.w * z.weftRate s) *
        (z.weaver s U).leak (z.weaver s V) := by
  rw [mul_assoc,z.weaver_leak h.live,mul_sub]
  have i := h.kernel_leak U V
  dsimp only at i
  xtrop only [i,h.fee a g d (u.sup v),h.fee a g d v]


variable {X Y : (z.X s).Flag}

/-- VL overhang comparison, integrated. -/
theorem weave_over (x : X.Fits m) (y : Y.Fits m)
    (u : ∀ t, z.Stable s m (X.cut t)) (v : ∀ t, z.Stable s m (Y.cut t)) :
    (r.φ z s X).over (r.φ z s Y) ≤ₐ[z.G.res m.v] (z.G.res r.w * z.weftRate s) *
      (z.weave s X).over (z.weave s Y) := by
  layer t
  rw [h.cut_φ,h.cut_φ,z.cut_weave,z.cut_weave]
  by_cases p : m.Mod t
  · right
    exact ⟨h.weave_leak a g d (u t) (v t), by xrtrop only [p,g]⟩
  · left
    rw [x.far p,y.far p,Sub.leak_self,Sub.leak_self,mul_zero]


theorem weave_owe (x : X.Fits m) (y : Y.Fits m)
    (u : ∀ t, z.Stable s m (X.cut t)) (v : ∀ t, z.Stable s m (Y.cut t))
    {q : z.G.R} (p : m.Mod q.val) :
    (r.φ z s X).owe (r.φ z s Y) q ≤ₐ[z.G.res m.v] (z.G.res r.w * z.G.res s.nu) *
      (z.weave s X).nowe (z.weave s Y) q := by
  have i : (r.φ z s X).owe (r.φ z s Y) q ≤ₐ[z.G.res m.v]
      (z.G.res r.w * z.weftRate s) * (z.weave s X).owe (z.weave s Y) q := by
    rw [Flag.owe_eq_val,Flag.owe_eq_val,h.φ_eq,Station.weave,
      ←CutMap.map_shift,←CutMap.map_shift,←h.φ_eq]
    exact h.weave_over a g d (x.shift p) y (fun _ => by rw [Flag.cut_shift]; apply u) v
  have ux : (z.weave s X).Fits m := x.map _
  have uy : (z.weave s Y).Fits m := y.map _
  have e := (z.weave s X).nowe_eq (z.weave s Y) q
  rw [eq_div_iff (z.weft s).volumeUnit_pos.ne',
    (z.weftOK (by xtrop only [d,g])).unit_weft] at e
  rw [←e] at i
  rw [mul_assoc,mul_left_comm (z.weftRate s),mul_comm _ (z.weftRate s * _), ←mul_assoc] at i
  have e : z.G.res r.w * (z.weftRate s * (z.weft s).dim) =ₐ[z.G.res m.v]
      z.G.res r.w * z.G.res s.nu := by
    xrtrop only [h.live.weft_dim,d,g,a]
  xrtrop only [i,e,ux.nowe uy p,g]


end Fits

/-- Chamber capacity, volume per unit width. -/
abbrev capacity (r : Aperture) (z : Station) := z.G.res (r.h * r.mass)

theorem Solid.area (a : r.Solid z m) (g : m ≤ z.u) :
    (r.chamber z).volumeUnit = z.G.res r.w * r.capacity z := by
  rw [(a.spacious g).2.2,a.ok.dim, mul_left_comm]
  exact Scale.res_mul (by xtrop only [a,g]) (by xtrop only [a,g,a.ok.mass])

theorem Fits.fee_bound (h : r.Fits z s) (a : r.Solid z m)
    (g : m ≤ z.u) (d : s.Good m)
    {X Y : (z.X s).Flag} (x : X.Fits m) (y : Y.Fits m)
    (u : ∀ t, z.Stable s m (X.cut t)) (v : ∀ t, z.Stable s m (Y.cut t))
    {q : z.G.R} (p : m.Mod q.val) :
    r.capacity z * (r.φ z s X).nowe (r.φ z s Y) q ≤ₐ[z.G.res m.v]
      z.G.res s.nu * (z.weave s X).nowe (z.weave s Y) q := by
  have i := h.weave_owe a g d x y u v p
  have e := (r.φ z s X).nowe_eq (r.φ z s Y) q
  rw [eq_div_iff (r.chamber z).volumeUnit_pos.ne',mul_comm,a.area g,mul_assoc] at e
  rw [←e,mul_assoc] at i
  xrtrop only [i,a,g]

end Aperture
end OAI.NumberTheory.RankCircuits.Square
