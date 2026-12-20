/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Showpiece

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

namespace Play

/-- Local gain. Includes the global trace subtraction. -/
def movement (t : f.Play) (l : Side z) (V : (z.X l.s).Flag) (v : Slot) :=
  gain t.Δ l.ρ (z.weave v (l.base v)) (z.weave v (z.arcFlags l.s v V))
    (z.weave v (l.vote v))

/-- Side contribution on a slot. -/
def leg (t : f.Play) (l : Side z) (V : (z.X l.s).Flag) (p : z.G.R) (v : Slot) :=
  z.G.res v.nu * (p/(4*l.ρ)*t.movement l V v + 2*p*z.G.res f.η*t.ρ)

@[legal] theorem legal_movement (t : f.Play) (l : Side z) (V) :
    Legal (t.movement l V) := by unfold movement; legal

namespace Equipped

variable {t : f.Play} {u B A} (e : t.Equipped u B A)
include e

/-- The owed budget, with arbitrary comparator C. -/
theorem owes {v X Y} (fit : (f.vat u).Fits z v) (good : v.Good f.m) (vol : v.nu = u.nu)
    (x : f.Still v X) (y : f.Still v Y) (l : k.Receives v t.Z X)
    {C} (j : ((f.vat u).φ z v Y).nowe C 0 ≺ z.G.res f.h)
    {q : z.G.R} (p : f.m.Mod q.val) :
    let a := t.cellar u B A
    a.c * A.nowe C q ⪯ₒ[a.ν*a.h] a.ν * (z.weave v X).nowe (z.weave v Y) q + a.r := by
  intro a
  have F := e.fee fit x.fits l
  have G := fit.fee_bound (solid e.size) f.photo.1 good x.fits y.fits x.soft y.soft p
  rw [vol] at G
  let D := (f.vat u).φ z v X
  let E := (f.vat u).φ z v Y
  change a.c * D.nowe E q ≤ₐ[_] a.ν * _ at G
  change a.c * A.nowe D 0 ≤ₐ[_] a.r at F
  change E.nowe C 0 ≺ a.h at j
  have h : a.Scales := e.scales
  have m : 1 ≼ₐ[z.G.res f.m.v] a.ν*a.h := by
    dsimp only [a,cellar]
    xrtrop only [e.size,f.range]
  have i := mul_le_mul_of_nonneg_left (A.nowe_lipschitz_one_side C D E q)
    (show 0 ≤ a.c by xtrop only [h])
  xtrop only [F,G,j,h,m,i,a.c*(E.nowe C 0)]


theorem win {l : Side z} {V} (face : f.Face l) (play : t.Presents l V)
    {v} (fit : (f.vat u).Fits z v) (sub : v ≤ l.s) (size : Sized f.ε f.ξ v) (vol : v.nu = u.nu)
    {C} (test : l.Test f.q f.ε (f.vat u) v B C) :
    (t.cellar u B A).Win C l.ρ (t.movement l V v) := by
  have h := face.read size sub (by rfl) test
  unfold movement
  change Cellar.Win _ _ _ (gain (t.cellar u B A).Δ _ _ _ _)
  apply Cellar.Run.win e.sound
  refine ⟨?_, (z.weftOK (by xtrop only [size])).unit_weft,
    h.bound, h.trace_h, h.trace_C, h.power, h.left, h.right, ?_⟩
  · dsimp only [Cellar.Radius,cellar,Side.ρ]
    xrtrop only [face.radius]
  · intro s lo hi
    have p : f.m.Mod s.val := by
      unfold Side.ρ at lo hi
      xrtrop only [lo,hi,face.radius,f.range]
    exact e.owes fit (f.photo.good size) vol
      (play.probe.arc face.live sub) (face.vote.arc face.live sub)
      (play.receives.arc face.live sub) h.cast p


theorem coupe {l r : Side z} (pair : f.Pair l r)
    {v C E P} (test : Tests l r f.q f.ε f.η (f.vat u) u v B C E P)
    (p : Suffix f.m (f.vat u) P) :
    (t.cellar u B A).Coupe C E P l.ρ r.ρ (mix l r) := by
  have i := pair.left.radius
  have j := pair.right.radius
  refine ⟨by unfold mix; xtrop only [i,j], by unfold mix; xtrop only [i,j], ?_, ?_, ?_, ?_⟩
  · unfold mix Side.ρ
    xrtrop only [i,j]
  · dsimp only [cellar]
    xrtrop only [test.2.2.1]
  · dsimp only [cellar,Side.ρ]
    rw [←Scale.res_min (by xtrop only [i]) (by xtrop only [j]),
      ←Scale.res_mul (by xtrop only) (by xtrop only [i,j])]
    have h := test.2.2.2
    have b : f.η * min l.d r.d ≼ f.ε := by xtrop only [i,j]
    generalize f.η * min l.d r.d = d at *
    xrtrop only [h,b]
  · dsimp only [cellar]
    xrtrop only [e.spot.neutral p,f.range]

end Equipped


/-- Cell payment inequality at any probability up to a quarter. -/
theorem flute [Soundness] {t : f.Play} {l r : Side z} {X Y}
    (pair : f.Pair l r) (x : t.Presents l X) (y : t.Presents r Y)
    {p : z.G.R} (nn : 0 ≤ p) (le : p ≤ 1/4) {u v}
    (c : Cell f.ξ l.s r.s u v) :
    0 ⪯ₒ[z.G.res u.nu * z.G.res f.h]
      t.leg l X p u + t.leg r Y p v + t.fund.grant u.a u.b := by
  obtain ⟨L,R⟩ := c.sizes pair.left.size pair.right.size
  obtain ⟨_,e⟩ := equip pair.left L c.left.le x.base
  obtain ⟨_,d,s⟩ := pair.diag
  have test := d u v c
  obtain ⟨lf,rf⟩ := f.photo.fits L (safe L) R (c.bond pair.bond)
  have vol := c.2.2.2.2.nu
  rw [leg,leg,vol]
  have answer := Cellar.Coupe.toast e.sound e.rebate nn le
    (e.win pair.left x lf c.left.le L rfl test.1)
    (e.win pair.right y rf c.right.le R vol test.2.1)
    (e.coupe pair test (s u v c))
  exact answer

end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
