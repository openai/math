module

public import OAI.NumberTheory.ShaAV.PV.Forms
public import OAI.NumberTheory.ShaAV.Analytic.Defs
public import OAI.NumberTheory.ShaAV.Metric.Size
public import OAI.NumberTheory.ShaAV.Metric.Slack
public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.Smooth.Arc

/-!
# Coordinate discs

The implicit formal chart in every absolute value; also after translation.
This file gives the interface; the implementation yields an instance
of `DiscKit`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV

variable {X : AV}

namespace AV.Params

variable (p : X.Params)

/-- Evaluation of the formal chart where it gives a point.
Only used within an open disc of validity. -/
def disc (w : World) (t : Fin X.g → ℂ) : X :=
  Classical.epsilon fun x =>
    X.coord x X.den ≠ 0 ∧
    ∀ j, X.aff x X.den j = w.sum ((p.arc 0).coord j) t

/--
A radius of validity of the chart. On the polydisc of radius `r`, `disc`
is bi-Lipschitz, with inverse `p.eval`; and its image contains the open
`r ^ 2` chord-ball. The affine coordinates are analytic on the disc, with
series at each point given by the formal `arc` there.

The fields with `add_` prefix give uniform versions after translation by
an arbitrary point, under standardness and algebraicity assumptions.
-/
structure Disc (w : World) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  mat (a : Fin X.g) (j : X.ι) : w.v (p.mat a j) ≤ r⁻¹
  zero : p.disc w 0 = 0
  reg {t : Fin X.g → ℂ} (ht : w.sup t < r) : p.Reg (p.disc w t)
  eval {t : Fin X.g → ℂ} (ht : w.sup t < r) : p.eval (p.disc w t) = t
  lip {s t : Fin X.g → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    X.chord w (p.disc w s) (p.disc w t) ≤ w.sup (s - t) / r
  antilip {s t : Fin X.g → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    w.sup (s - t) ≤ X.chord w (p.disc w s) (p.disc w t) / r
  surj {x} (hx : X.chord w x 0 < r ^ 2) : ∃ t, w.sup t < r ∧ p.disc w t = x
  analytic (j) :
    w.Analytic (fun _ => r) (fun t => X.aff (p.disc w t) X.den j)
  aff_bound {t : Fin X.g → ℂ} (ht : w.sup t < r) (j) : w.v (X.aff (p.disc w t) X.den j) ≤ r⁻¹
  seriesAt {t : Fin X.g → ℂ} (ht : w.sup t < r) (j) :
    w.seriesAt (fun t' => X.aff (p.disc w t') X.den j) t =
      (p.arc (p.disc w t)).aff X.den j
  gauss (j) :
    w.Gauss (fun _ => r) ((p.arc 0).coord j) r⁻¹
  act {w' : World} {g : OAI.NumberTheory.ShaFiniteness.AutC} (hg : X.Stable g)
      (hp : ∀ a j, g (p.mat a j) = p.mat a j)
      (hw : ∀ z, w'.v (g z) = w.v z) {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    X.act g (p.disc w t) = p.disc w' (g ∘ t)
  add_lip [X.Standard] [X.Algebraic] (x : X) {s t : Fin X.g → ℂ}
      (hs : w.sup s < r) (ht : w.sup t < r) :
    X.chord w (x + p.disc w s) (x + p.disc w t) ≤ w.sup (s - t) / r
  add_antilip [X.Standard] [X.Algebraic] (x : X) {s t : Fin X.g → ℂ}
      (hs : w.sup s < r) (ht : w.sup t < r) :
    w.sup (s - t) ≤ X.chord w (x + p.disc w s) (x + p.disc w t) / r
  add_surj [X.Standard] [X.Algebraic] {x y} (hy : X.chord w y x < r ^ 2) :
    ∃ t, w.sup t < r ∧ x + p.disc w t = y
  add_ne [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    X.coord (x + p.disc w t) i ≠ 0
  add_peak [X.Standard] [X.Algebraic] [OAI.NumberTheory.RankCircuits.Mist.Ultra w.v]
      {x i} (hi : X.Peak w x i) {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    X.Peak w (x + p.disc w t) i
  add_analytic [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i) (j) :
    w.Analytic (fun _ => r) (fun t => X.aff (x + p.disc w t) i j)
  add_seriesAt_eval [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {t : Fin X.g → ℂ} (ht : w.sup t < r) (j) :
    w.seriesAt (fun t' => X.aff (x + p.disc w t') i j) t =
      (p.arc (p.disc w t)).eval (fun y => X.aff (x + y) i j)
  add_gauss_eval [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i) (j) :
    w.Gauss (fun _ => r) ((p.arc 0).eval (fun y => X.aff (x + y) i j)) (w.loss 2)
  add_form_analytic [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) :
    w.Analytic (fun _ => r)
      (fun t => f (x + p.disc w t) / X.coord (x + p.disc w t) i ^ d)
  add_form_seriesAt_eval [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    w.seriesAt (fun t' => f (x + p.disc w t') / X.coord (x + p.disc w t') i ^ d) t =
      (p.arc (p.disc w t)).eval (fun y => f (x + y) / X.coord (x + y) i ^ d)

/-- An inverse radius; used when the data are algebraic. -/
def discSlack : Slack :=
  Classical.epsilon fun C => ∀ w, p.Disc w (C w)⁻¹

end AV.Params

class DiscKit : Prop where
  local_disc {X : AV} (p : X.Params) (w : World) : ∃ r, p.Disc w r
  global_disc {X : AV} [X.Algebraic] {p : X.Params} (hp : p.Defined OAI.NumberTheory.ShaFiniteness.alg)
    (w : World) : p.Disc w (p.discSlack w)⁻¹
  arc_gauss {X : AV} [X.Algebraic] {p : X.Params} (hp : p.Defined OAI.NumberTheory.ShaFiniteness.alg)
    {x : X} (hx : X.Rat OAI.NumberTheory.ShaFiniteness.alg x) (h : p.Reg x) :
    ∃ C : Slack, ∀ (w : World) j, w.Gauss (fun _ => (C w)⁻¹) ((p.arc x).coord j) (C w)

end SAV
