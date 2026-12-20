/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Refrain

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

/-- Power correction in global units on one side. -/
def power (l : Side z) (V : (z.X l.s).Flag) : ℝˢ :=
  let W := z.weave l.s
  ((W V).nd (W l.L)).val ^ 2 - ((W l.y).nd (W l.L)).val ^ 2

/-- Side contribution in global units. -/
def line (t : f.Play) (l : Side z) (V : (z.X l.s).Flag) (p : ℝˢ) :=
  p / (2*l.d) * l.s.nu * power l V / 2 +
    4 * f.η * f.ε * (p * l.s.nu / (2*f.ε)) * t.ρ.val

variable {t : f.Play} {l r : Side z} {V : (z.X l.s).Flag}


variable [Soundness]

theorem movement_full (a : f.Face l) (x : t.Presents l V) :
    (t.movement l V l.s).val =ₐ[f.m.v] power l V := by
  have g : l.s.Good k.f := by xtrop only [a.good,f.range]
  have i : k.Portrait l.s t.Y l.y := by rw [x.base]; exact t.set.portrait g
  simp only [movement,gain,power,Side.base,Side.vote,z.arcFlags_self a.live,Δ,Side.ρ]
  xrtrop only [(x.portrait.weave_dist g).ntr,(i.weave_dist g).ntr,f.range,a.radius]


omit [Soundness] in
private theorem val_dot {G m : Scale} (h : m ≤ G) {a b c : ℝˢ} {x y : G.R}
    (ha : m.Mod a) (hb : m.Mod b) (e : x.val =ₐ[m.v] c) :
    (G.res a * x + G.res b * y).val =ₐ[m.v] a * c + b * y.val := by
  have i : ((G.res a).val - a) * x.val =ₐ[m.v] 0 := by xrtrop
  have j : ((G.res b).val - b) * y.val =ₐ[m.v] 0 := by xrtrop
  have l : a * (x.val - c) =ₐ[m.v] 0 := by xtrop
  rw [Scale.R.val_add, Scale.R.val_mul,Scale.R.val_mul]
  xtrop


theorem line_eq (a : f.Face l) (x : t.Presents l V) {p : ℝˢ} (m : p ≼ 1) :
    (t.leg l V (z.G.res p) l.s).val =ₐ[f.m.v] t.line l V p := by
  let A := l.s.nu * (p / (4*l.d))
  let B := l.s.nu * (2*p*f.η)
  have eq : t.line l V p = A * power l V + B * t.ρ.val := by
    unfold line A B
    field_simp [(show f.ε ≠ 0 by xtrop only),a.radius.1.ne']
    ring
  have ne : z.G.Mod l.s.nu := by xtrop only [a.size]
  have pd : z.G.Mod p := by xtrop only [m]
  have d : z.G.Mod (4*l.d) ∧ ¬ z.G.Tiny (4*l.d) := by xtrop only [a.radius]
  have ra : z.G.res A = z.G.res l.s.nu * (z.G.res p / (4*l.ρ)) := by
    rw [Scale.res_mul ne (by xtrop only [pd,d]), Scale.res_div pd d.1 d.2,
      Scale.res_mul (by xtrop only) (by xtrop only [a.radius]),Scale.res_ofNat]
  have rb : z.G.res B = z.G.res l.s.nu * (2*z.G.res p*z.G.res f.η) := by
    rw [Scale.res_mul ne (by xtrop only [pd]), Scale.res_mul (by xtrop only [pd]) (by xtrop only),
      Scale.res_mul (by xtrop only) pd, Scale.res_ofNat]
  rw [eq,leg,mul_add,←mul_assoc,←ra,←mul_assoc (z.G.res l.s.nu),←rb]
  exact val_dot (by xtrop only [f.range]) (by unfold A; xtrop only [a.size,a.radius,m])
    (by unfold B; xtrop only [a.size,m]) (movement_full a x)

theorem lyrics {L} (pair : f.Pair l r) (x : t.Presents l V) (y : t.Presents r L)
    {p : ℝˢ} (nn : 0 ≤ p) (le : p ≤ 1/4) :
    0 ⪯ₒ[f.ε * f.h] t.line l V p + t.line r L p + (t.fund.grant l.s.a l.s.b).val := by
  have m : p ≼ 1 := by xtrop only [nn,le]
  have np : 0 ≤ z.G.res p := by xrtrop only [nn,m]
  have b : z.G.res p ≤ 1/4 := by xrtrop only [le,m]
  xrtrop only [refrain pair x y np b,line_eq pair.left x m,line_eq pair.right y m]

end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
