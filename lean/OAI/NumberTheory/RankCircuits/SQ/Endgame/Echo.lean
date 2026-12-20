/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Anchor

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

variable {s : t.Study}

omit [Soundness] [Tight] in
private theorem huber_lower {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {r d e : ℝˢ}
    (m : G.Mod r) {Y P T L : V.Flag} (h : L.Nudged Y r)
    (n : d ≺ e) (p : (P.nd Y).val ≼ d) (q : (T.nd L).val ≺ e) :
    ((P.nd L).val ^ 2 - (Y.nd L).val ^ 2)/2 ≲[d*e]
    (huber P T (G.res r)).val - (huber Y T (G.res r)).val := by
  let x := -(G.res r)
  have plus : (P.ntail T x).val ^ 2 ≐[d*e] (Y.ntail T x).val ^ 2 := by
    have a := P.abs_ntail_sub T Y T x
    rw [T.nd_self] at a
    have b := P.abs_ntail_sub T Y L x
    rw [show Y.ntail L x = 0 from h.symm.ntail_stop m] at b
    xrtrop +cash only [n,p,q,a,b]
  have minus : (T.ntail P x).val ^ 2 ≐[d*e] (T.ntail Y x).val ^ 2 := by
    have a := T.abs_ntail_sub P T Y x
    rw [T.nd_self] at a
    have b := T.abs_ntail_sub P L Y x
    rw [show L.ntail Y x = 0 from h.ntail_stop m] at b
    xrtrop +cash only [n,p,q,a,b]
  have f := Flag.nd_square_diff_val P Y L T
  rw [L.nd_comm T] at f
  unfold x at plus minus
  unfold huber
  xrtrop +cash only [plus,minus,p,q,f]

omit [Soundness] [Tight] in
theorem hd_le (t : Tableau k I) (i) (X Y : t.Flag i) :
    0 ≤ t.hd i X Y ∧ t.hd i X Y ≤ 2 * (X.nd Y).val := by
  unfold Board.hd
  xrtrop +cash only [((k.weftOK (t.good_f i)).nd X Y).1,
    @Station.WeftOK.ratio_two z (t.s i)]

variable {δ : ℝˢ} {L : t.Flags}

theorem Sharp.step (w : s.Sharp δ L) (i) : (L i).Nudged (t.y i) (t.r i) :=
  (w.ideal.nudge i).mono (t.r_eq i).1

theorem Sharp.echo_le (w : s.Sharp δ L) :
    t.echoCost t.y L s.P ≲[t.ε ^ 2 / t.b] s.thrust := by
  unfold Board.echoCost thrust
  focus_sum
  intro i
  have p : t.hd i (s.P i) (t.y i) ≼ t.ε/t.b := by
    xtrop only [s.P_near i, hd_le t i (s.P i) (t.y i)]
  have q : t.hd i (s.T i) (L i) ≺ t.ε := by
    xtrop only [w.near i, hd_le t i (s.T i) (L i)]
  have h : (z.weave (t.s i) (L i)).Nudged (z.weave (t.s i) (t.y i)) (t.r i) :=
    (w.step i).map _
  unfold Board.hd at *
  have g := huber_lower (by xtrop only) h (by xtrop only) p q
  rw [s.boost_eq, ← hw, mul_div_assoc]
  xtrop +cash only [g]

theorem Sharp.tight (w : s.Sharp δ L) : t.b * s.ρ ≲[t.ε] 2*(δ*t.H) := by
  have f := w.echo.bound s.Z s.P s.clean s.PP s.Z_box
    (fun i => (s.P_box i).mono (by xtrop +cash)) s.rho
  rw [t.h_eq, ← ρ, ← proxGap, show δ*t.ε*(t.H / t.ε) = δ*t.H by
    field_simp [t.movement.1.ne']] at f
  apply s.tighten
  · xtrop only [f,w.echo_le]
  · xtrop only [w.echo.gap]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study
