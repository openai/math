/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Charting
public import OAI.NumberTheory.RankCircuits.Weave.ArcMass
public import OAI.NumberTheory.RankCircuits.Weave.HorizontalMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

open Prism

namespace Scene

variable {f : Scene k}

namespace Still

variable {s : Slot} {X Y : (z.X s).Flag} (x : f.Still s X) (g : s.Good f.m)


private theorem weftClose (h : s.Good f.m) {d norm : z.G.R}
    (eq : norm = d / (z.weft s).volumeUnit) (m : f.m.Mod norm.val) :
    z.weftRate s * d =ₐ[z.G.res f.m.v] z.G.res s.nu * norm := by
  have live : z.Live s := by xtrop only [h,f.range]
  have e : z.weftRate s * (z.weft s).volumeUnit =ₐ[z.G.res f.m.v] z.G.res s.nu := by
    rw [(z.weftOK (by xtrop only [h,f.range])).unit_weft]
    xrtrop only [h,f.range,live.weft_dim]
  have aux : (z.weft s).volumeUnit * norm = d := by
    rw [eq,mul_div_cancel₀ _ (volumeUnit_pos _).ne']
  rw [←aux,←mul_assoc,AlmostEq,←sub_mul]
  have mn : norm ≼ₐ[z.G.res f.m.v] 1 := by xrtrop only [m,f.range]
  xtrop only [e,mn]

include x

theorem pieced : (z.rad s).Pieced f.m X := .of_cut x.fits fun t => (x.soft t).split

theorem weftFits {u} (hs : z.Live s) (sub : u.RadSub s) :
    (z.weaveArc s u X).Fits f.m :=
  (x.arc hs sub.le).fits.map (z.weaver u)

include g

theorem tr : f.Charted s (fun u => z.G.res u.mu * (z.arcFlags s u X).ntr) := by
  have hs : z.Live s := by xtrop only [g,f.range]
  refine (Charted.fromMass (z.radMass_tr hs x.pieced)).of_close ?_
  intro u _ h
  have hw := z.weftOK (s := u) (by xtrop only [h,f.range])
  rw [Flag.ntr_eq,←z.dim_X (by xtrop only [h,f.range]),←hw.unit_X,
    mul_div_cancel₀ _ (volumeUnit_pos _).ne']
  xtrop

theorem weave_tr :
    f.Charted s (fun u => z.G.res u.nu * (z.weaveArc s u X).ntr) := by
  have hs : z.Live s := by xtrop only [g,f.range]
  have w : s.Warm f.m z.G := by xtrop only [g,f.range]
  refine (Charted.fromMass (z.radMass_weave_tr hs w x.pieced x.fits)).of_close ?_
  intro u sub h
  exact weftClose h (Flag.ntr_eq _) (x.weftFits hs sub).ntr

theorem weave_sq (y : f.Still s Y) :
    f.Charted s (fun u => z.G.res u.nu * (z.weaveArc s u X).nd (z.weaveArc s u Y) ^ 2) := by
  have hs : z.Live s := by xtrop only [g,f.range]
  have w : s.Warm f.m z.G := by xtrop only [g,f.range]
  refine (Charted.fromMass
    (z.radMass_weave_d_sq hs w x.pieced y.pieced x.fits y.fits)).of_close ?_
  intro u sub h
  exact weftClose h (Flag.nd_sq _ _) (by
    xrtrop only [(x.weftFits hs sub).nd (y.weftFits hs sub),f.range])

end Still
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
