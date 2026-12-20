/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Study

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable [Soundness] [Tight]
variable {t : Tableau k I}

variable (s : t.Study)

/-- Anchor objective difference. -/
def clampback (j) :=
  t.game.costTerm (anchor j) (s.Pa j) (s.D j) -
  t.game.costTerm (anchor j) t.ya (s.D j)

/-- Main objective difference. -/
def boost (i) :=
  t.game.costTerm (main i) (s.P i) (s.T i) -
  t.game.costTerm (main i) (t.y i) (s.T i)

def thrust := ∑ i, s.boost i

theorem comparison :
    (k.height s.Z).val + s.thrust + s.clampback false + s.clampback true
      ≤ₐ[t.m.v] (k.height t.Y).val := by
  let team : t.game.Cards := stack t.y (fun _ => t.ya)
  have box : t.m.v ≤ t.game.A := by rw [span_eq]; xtrop +cash
  have y := t.valid.second
  have tm : t.game.Team t.Y team :=
    ⟨y.box.mono box, y.anchor.fixed,
     stack (fun i => (y.mainBox i).mono box) (fun _ => y.anchorBox.mono box),
     stack y.main (fun _ => y.anchor)⟩
  have w := s.u.wins s.draw s.paid tm 0 le_rfl zero_le_one
  rw [Scale.R.val_zero,mul_zero,zero_mul,add_zero] at w
  have split : s.thrust + s.clampback false + s.clampback true =
      (∑ i, t.game.costTerm i (s.u.roster s.draw i) (s.u.x.T i)) -
      (∑ i, t.game.costTerm i (team i) (s.u.x.T i)) := by
    rw [← Finset.sum_sub_distrib,stack_sum,add_assoc]
    rfl
  rw [add_assoc (a := (k.height s.Z).val), add_assoc, split,Z]
  unfold Sweep.totalCost at w
  xtrop +cash only [w,t.tilt_eq,t.Y_fits.nnorm]

theorem boost_eq (i) :
    s.boost i = t.hw i *
      ((huber (z.weave (t.s i) (s.P i)) (z.weave (t.s i) (s.T i)) (z.G.res (t.r i))).val -
       (huber (z.weave (t.s i) (t.y i)) (z.weave (t.s i) (s.T i)) (z.G.res (t.r i))).val) := by
  rw [mul_sub]; rfl

theorem boost_lo (i) :
    -3 * (t.hw i * t.d i) * s.ρ ≤ₐ[t.m.v] s.boost i := by
  have lip := (t.game.circle (main i)).huber_move
    (z.weave (t.s i) (s.T i)) (z.weave (t.s i) (t.y i)) (z.weave (t.s i) (s.P i))
  rw [Flag.nd_comm] at lip
  rw [boost_eq]
  rw [radius_eq] at lip
  have d := s.main_h i
  unfold Board.hd at d
  have m : (huber (z.weave (t.s i) (t.y i)) (z.weave (t.s i) (s.T i)) (z.G.res (t.r i))).val -
           (huber (z.weave (t.s i) (s.P i)) (z.weave (t.s i) (s.T i)) (z.G.res (t.r i))).val
           ≤ₐ[t.m.v] 3 * t.d i * s.ρ := by
    xrtrop +cash only [lip,d]
  xtrop +cash only [m]

theorem thrust_lo : -3*t.H*s.ρ ≤ₐ[t.m.v] s.thrust := by
  unfold H thrust; focus_sum; exact s.boost_lo

private def dist (t : Tableau k I) (X Y : t.AN) :=
  ((z.weave t.a X).nd (z.weave t.a Y)).val

private theorem clampback_eq (j) :
    s.clampback j = t.peg j * ((dist t (s.Pa j) (s.D j)) ^ 2 -
      (dist t t.ya (s.D j)) ^ 2) / 2 := by
  have d : (s.D j).box (t.game.wall (anchor j)) := s.u.target_box _
  have p : (s.Pa j).box t.game.stop := s.u.answer_box (anchor j) _
  have y : t.ya.box t.game.stop :=
    t.valid.second.anchorBox.mono (by rw [stop_eq]; xtrop +cash)
  rw [clampback,t.game.fullTerm (anchor j) p d (t.whole j),
    t.game.fullTerm (anchor j) y d (t.whole j),
    t.peg_eq,mul_sub,sub_div]
  rfl

private theorem D_close (j) :
    dist t (t.view j) (s.D j) ≤ₐ[t.m.v] 2 * t.ε ^ 3 := by
  unfold dist
  rw [Flag.nd_comm]
  xrtrop +cash only [(s.pose j).near,
    ((k.weftOK t.good_anchor_f).nd (s.D j) (t.view j)).1,
    @Station.WeftOK.ratio_two z t.a]

omit [Tight] in
private theorem global_sq {X : k.space.Flag} {F : t.AN}
    (h : k.Portrait t.a X F) (c : t.m.Mod (k.height X).val)
    (f : X.Fits t.m) (j) :
    (dist t F (t.view j)) ^ 2 =ₐ[t.m.v] (X.nd (t.global j)).val ^ 2 := by
  unfold dist
  have e := h.nd_low t.good_anchor_f (t.alignment j).anchor
    (by xtrop) t.deep c (t.alignment j).height f (t.global_fits j)
  xrtrop +cash only [e,f.nd (t.global_fits j)]

private theorem lower (j) :
    t.peg j * (((dist t (s.Pa j) (t.view j)) ^ 2 -
      (t.Y.nd (t.global j)).val ^ 2) / 2 - s.ρ * (2 * t.ε ^ 3))
      ≤ₐ[t.m.v] s.clampback j := by
  rw [s.clampback_eq,mul_div_assoc]
  have mul : ∀ {x y : ℝˢ}, x ≤ₐ[t.m.v] y → t.peg j * x ≤ₐ[t.m.v] t.peg j * y := by
    intros; xtrop
  apply mul
  · have f := Flag.nd_square_diff_val (z.weave t.a (s.Pa j)) (z.weave t.a t.ya)
      (z.weave t.a (t.view j)) (z.weave t.a (s.D j))
    have e := global_sq t.valid.second.anchor t.valid.second.height t.Y_fits j
    have d := s.D_close j
    unfold dist at *
    xrtrop +cash only [s.anchor_h j,d,e,f]

theorem height : t.m.Mod (k.height s.Z).val := by
  have low (j) : t.m.Mod (min (s.clampback j) 0) := by
    xtrop only [s.lower j,t.Y_fits.nd (t.global_fits j)]
  xrtrop only [s.comparison,s.thrust_lo,low true,low false,k.height_nonneg s.Z,
    t.valid.second.height]

theorem clampback_lo (j) :
    t.peg j * (((s.Z.nd (t.global j)).val ^ 2 -
      (t.Y.nd (t.global j)).val ^ 2) / 2 - s.ρ * (2 * t.ε ^ 3))
      ≤ₐ[t.m.v] s.clampback j := by
  xtrop +cash only [s.lower j,global_sq (s.AP j) s.height s.Z_fits j]

def proxGap := prox k t.lam t.X s.Z - prox k t.lam t.X t.Y

theorem stabilizer :
    s.proxGap + s.thrust + t.b * s.ρ ^ 2 / 2
      ≤ₐ[t.m.v] ((t.lam+t.b) * (2*t.ε ^ 3)) * s.ρ := by
  have x := s.clampback_lo false
  have y := s.clampback_lo true
  simp only [peg,global,Flag.nd_self,Scale.R.val_zero] at x y
  rw [← ρ] at y
  unfold proxGap prox
  xtrop +cash only [x,y,s.comparison]

theorem tighten {d : ℝˢ}
    (bound : 0 ≲[t.ε ^ 2/t.b] s.proxGap + s.thrust + d * s.ρ)
    (nn : 0 ≤ d) :
    t.b * s.ρ ≲[t.ε] 2*d := by
  have w : (t.b*s.ρ - 2*d - 2*((t.lam+t.b) * (2*t.ε ^ 3))) * s.ρ
      ≲[t.ε ^ 2/t.b] 0 := by
    xtrop +cash only [bound,s.stabilizer]
  xtrop +cash only [nn,w]

theorem coarse : t.b * s.ρ ≲[t.ε] 6 * t.H := by
  rw [show 6*t.H = 2*(3*t.H) by ring]
  apply s.tighten
  · unfold proxGap
    xtrop +cash only [t.valid.prox s.Z s.Z_box (s.AP true).fixed, s.thrust_lo]
  · xtrop

theorem rho : s.ρ ≼ t.ε / t.b := by xtrop only [s.coarse]

theorem Pa_near (j) : ((s.Pa j).nd t.ya).val ≺ t.b⁻¹ := by
  xrtrop only [s.anchor_v j,s.rho]

theorem P_near (i) : ((s.P i).nd (t.y i)).val ≼ t.ε / t.b := by
  xrtrop only [s.main_v i,s.rho]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study
