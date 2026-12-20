/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Breath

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

open Eng

variable {I : Type}

/-- A flash synchronized to the scene with center. -/
structure Stage (f : Scene k) (Q : Board z (I × Bool))
    (y : ∀ s, (z.X s).Flag) (L : Q.Flags) (Y : k.space.Flag) : Prop where
  flash : k.Flash f.m f.p f.ε f.ξ f.η Q y L
  center : k.Backdrop f.m Y y
  diag (i) : Illuminated f.p f.m (side Q y L (i,true)) (side Q y L (i,false))
    f.q f.ε f.ξ f.η f.w

namespace Stage

variable {Q : Board z (I × Bool)} {y : ∀ s, (z.X s).Flag} {L : Q.Flags}
  {Y : k.space.Flag} (h : f.Stage Q y L Y)
include h

theorem size (i) : Sized f.ε 1 (Q.s i) := by
  have a := h.flash.fair
  xtrop only [a.freq i,a.broad i,a.thickness i]

theorem good (i) : (Q.s i).Good k.f := by xtrop only [h.size i]


variable [Soundness]

theorem still {i V X} (p : k.Portrait (Q.s i) X V) (x : V.Fits f.m) :
    f.Still (Q.s i) V :=
  ⟨x,fun t => (p.cut t).paid.stable (h.good i)⟩

theorem face (i) : f.Face (side Q y L i) :=
  let r := h.flash.fair.radius i
  let n := h.flash.nudge i
  let b := h.center.boxes (Q.s i)
  ⟨h.size i,r,n,h.still (h.center.portrait (h.good i)) (b.fits (by xtrop only)),
    (n.box b).fits (by xtrop only [r]),h.flash.stable i⟩

theorem pair (i) : f.Pair (side Q y L (i,true)) (side Q y L (i,false)) :=
  ⟨h.face _,h.face _,h.flash.bonds i,h.diag i⟩

theorem held (i) : f.Held (side Q y L i) := by
  rcases i with ⟨i,_|_⟩
  · exact (h.pair i).held.2
  · exact (h.pair i).held.1

theorem ideal : Q.Ideal f.ε (fun i => y (Q.s i)) L := by
  refine ⟨h.flash.nudge, fun i => ?_, fun i => ?_⟩
  all_goals
    have s := h.held i
    dsimp only [Held,side] at s
    xrtrop only [s]

end Stage
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
