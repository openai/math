/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Assembly.NearFlag
public import OAI.NumberTheory.RankCircuits.Echo.Resonance
public import OAI.NumberTheory.RankCircuits.Echo.Smaller
public import OAI.NumberTheory.RankCircuits.Echo.SlotFee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

open Prism

/-- The scene parameters. h is the target scale (ε / stabilizer). -/
structure Scene (k : Setup z) where
  m : Scale
  p : HPrime
  ε : ℝˢ
  ξ : ℝˢ
  w : ℝˢ
  q : ℝˢ
  η : ℝˢ
  h : ℝˢ
  range : m < k.g
  photo : Photo z m p ε ξ
  width : 0 < w ∧ w ≺ h ∧ m.Mod w⁻¹
  target : 0 < h ∧ h ≺ ε ∧ ε * ξ ≺ h
  blur : 0 ≤ η ∧ η ≼ 1
  speed : 0 < q ∧ ε ≼ₐ[q] h

namespace Scene

@[trop_trigger Scene.ε, trop_trigger Scene.ξ, trop_trigger Scene.η, trop_trigger Scene.w, trop_trigger Scene.h, trop_trigger Scene.q, trop_trigger Scene.m]
theorem trigger (f : Scene k) : f.m < k.g ∧ Photo z f.m f.p f.ε f.ξ ∧
    (0 < f.w ∧ f.w ≺ f.h ∧ f.m.Mod f.w⁻¹) ∧
    (0 < f.h ∧ f.h ≺ f.ε ∧ f.ε * f.ξ ≺ f.h) ∧
    (0 ≤ f.η ∧ f.η ≼ 1) ∧
    (0 < f.q ∧ f.ε ≼ₐ[f.q] f.h) :=
  ⟨f.range,f.photo,f.width,f.target,f.blur,f.speed⟩


variable (f : Scene k)

/-- Bounded stable flag (m box; stability through k.f). -/
structure Still (s : Slot) (X : (z.X s).Flag) : Prop where
  fits : X.Fits f.m
  stable (t) : z.Stable s k.f (X.cut t)

/-- A side on a broad slot in the scene. -/
structure Face (e : Side z) : Prop where
  size : Sized f.ε 1 e.s
  radius : 0 < e.d ∧ e.d ≼ f.ε ∧ f.ε ≼ e.d
  nudge : e.L.Nudged e.y e.d
  base : f.Still e.s e.y
  vote : f.Still e.s e.L

/-- The two matched sides. -/
structure Pair (l r : Side z) : Prop where
  left : f.Face l
  right : f.Face r
  bond : Bond f.p l.s r.s
  diag : Illuminated f.p f.m l r f.q f.ε f.ξ f.η f.w

variable {f}

theorem Still.arc {s u X} (x : f.Still s X) (live : z.Live s) (sub : u ≤ s) :
    f.Still u (z.arcFlags s u X) where
  fits := by rw [z.arcFlags_eq live sub]; exact x.fits.map _
  stable t := by
    rw [z.cut_arcFlags live sub]
    exact (x.stable t).res_image live (by xtrop only) sub

theorem Still.soft {s X} (x : f.Still s X) (t) : z.Stable s f.m (X.cut t) :=
  (x.stable t).weaken (by xtrop only [f.range])

namespace Face
variable {e : Side z} (a : f.Face e) {u : Slot}
include a


theorem good : e.s.Good f.m := f.photo.parent a.size
theorem live : z.Live e.s := by xtrop only [f.range,a.good]

theorem bound (sub : u ≤ e.s) :
    (e.base u).nd (e.vote u) ≼ z.G.res f.ε := by
  have m : (e.vote u).Nudged (e.base u) e.d := by
    unfold Side.vote Side.base
    rw [z.arcFlags_eq a.live sub]
    exact a.nudge.map _
  rw [Flag.nd_comm]
  have q := m.nd_sq (by xtrop only [a.radius])
  xrtrop only [q,(e.vote u).nd₁_le_nd (e.base u),(e.vote u).nd₁_nonneg (e.base u),a.radius]

/-- The narrow vote motion in weave against ordinary. -/
theorem correction (size : Sized f.ε f.ξ u) (sub : u ≤ e.s) :
    let X := e.base u
    let Y := e.vote u
    let W := z.weave u
    let d := (W X).nd (W Y)
    d ≼ z.G.res f.ε ∧
    (d^2 ⪯ₒ[z.G.res f.ε * z.G.res f.h] X.nd Y ^ 2) ∧
    (W X).ntr - (W Y).ntr - (X.ntr - Y.ntr) ≺ z.G.res f.h := by
  dsimp only
  have i := z.weftOK (s := u) (by xtrop only [size])
  have r : (z.G.res (u.b/u.a) - 1)*z.G.res f.ε ≺ z.G.res f.h := by
    xrtrop only [size,ratio u]
  have h : z.G.res f.h ≺ z.G.res f.ε := by xrtrop only
  xtrop only [h,(e.base u).nd₁_nonneg (e.vote u),a.bound sub,(i.nd_sq (e.base u) (e.vote u)).1,
    i.abs_ntr (e.base u) (e.vote u),r,(e.base u).nd₁_le_nd (e.vote u)]


/-- Consequences of one diagnostic side test. -/
structure Readings (f : Scene k) (e : Side z) (r : Aperture)
    (u : Slot) (B C : (r.chamber z).Flag) : Prop where
  trace : (e.base u).ntr - (e.vote u).ntr ≺ z.G.res f.h
  trace_h : (z.weave u (e.base u)).ntr - (z.weave u (e.vote u)).ntr ≺ z.G.res f.h
  bound : (z.weave u (e.base u)).nd (z.weave u (e.vote u)) ≼ z.G.res f.ε
  trace_C : B.ntr - C.ntr ≺ z.G.res f.h
  cast : (e.castVote r u).nowe C 0 ≺ z.G.res f.h
  left : B.ntail C (-e.ρ) ≺ z.G.res f.h
  right : C.ntail B (-e.ρ) ≺ z.G.res f.h
  power : (z.weave u (e.base u)).nd (z.weave u (e.vote u)) ^ 2
    ⪯ₒ[z.G.res f.ε * z.G.res f.h] B.nd C ^ 2

theorem read (size : Sized f.ε f.ξ u) (sub : u ≤ e.s)
    {r B C} (w : r.w = f.w)
    (test : e.Test f.q f.ε r u B C) :
    Readings f e r u B C := by
  obtain ⟨i,j,c,l,h,p⟩ := test
  rw [w] at c
  obtain ⟨b,q,t⟩ := a.correction size sub
  have tr : (e.base u).ntr - (e.vote u).ntr ≺ z.G.res f.h := by xrtrop only [i]

  refine ⟨tr, by xtrop only [t,tr], b, by xrtrop only [j], ?_,
    by xrtrop only [l], by xrtrop only [h], q.trans (by xrtrop only [p])⟩
  xrtrop only [c,(e.castVote r u).nowe_nonneg C 0,a.radius,size]

end Face


namespace Pair

variable {l r : Side z} (p : f.Pair l r) {u v : Slot}
include p

def _root_.OAI.NumberTheory.RankCircuits.SQ.Setup.Scene.SmallMeans
    (f : Scene k) (e : Side z) (u : Slot) : Prop :=
  (e.base u).ntr - (e.vote u).ntr ≺ z.G.res f.h ∧
  (z.weave u (e.base u)).ntr - (z.weave u (e.vote u)).ntr ≺ z.G.res f.h

theorem means (c : Cell f.ξ l.s r.s u v) :
    f.SmallMeans l u ∧ f.SmallMeans r v := by
  obtain ⟨_,d,_⟩ := p.diag
  obtain ⟨a,b,_⟩ := d u v c
  obtain ⟨s,t⟩ := c.sizes p.left.size p.right.size
  have i := p.left.read s c.left.le (by rfl) a
  have j := p.right.read t c.right.le (by rfl) b
  exact ⟨⟨i.trace,i.trace_h⟩,j.trace,j.trace_h⟩

end Pair
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
