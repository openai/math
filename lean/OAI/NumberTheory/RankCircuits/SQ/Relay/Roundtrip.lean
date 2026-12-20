/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Height
public import OAI.NumberTheory.RankCircuits.SQ.Metric
public import OAI.NumberTheory.RankCircuits.Tally.Cone

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable [Soundness]


variable {X : z.H.Obj} {i j : I}

/-- Marginal traces match to tolerance on good cuts. -/
def Marginal (R : CutMap (z.X (q.s i)) X) (Δ : z.G.R) :=
  ∀ {Y}, Y.box q.A → k.PaidFlag (q.s i) Y → (R.map Y).ntr - Y.ntr ≼ Δ * q.A₀

namespace Run

variable (u : q.Run) (d : I → q.game.D)

/-- Symmetric, vertical-only pair. -/
def profile (i j) :=
  q.r i * q.r j + u.vertical i (d i) * q.r j + q.r i * u.vertical j (d j)

theorem profile_symm (i j) : u.profile d i j = u.profile d j i := by
  unfold profile; ring

variable (R : CutMap (z.X (q.s i)) X) (S : CutMap (z.X (q.s j)) X)

/-- Squared-distance reward with residual bonus. -/
def prize :=
  u.pendulum R S d + (u.reply i (d i)).nd (u.target i) ^ 2 / 2 +
    q.r i * (u.answer i (d i)).nd₁ (u.reply i (d i))

private def drift := (q.circle i).area fun h =>
  (R.map (u.probe i (d i) h)).ntr - (u.probe i (d i) h).ntr

private def deltaN (Y) := Y.ntr - (R.map Y).ntr

/-- Accounting error for marginal traces. -/
private def offsetCost :=
  q.r i * (deltaN R (u.target i) - deltaN S (u.target j)) +
  q.r j * (deltaN R (u.reply i (d i)) - deltaN R (u.target i)) +
  q.r i * (2 * deltaN S (u.answer j (d j)) +
    ((u.answer i (d i)).ntr - (u.answer j (d j)).ntr)) +
  u.drift d R

private theorem inequality (one : X.unitView.mass = 1) (t : q.Tall i j) :
    u.profile d i j + u.prize d R S ≤
      (u.signal d R S + u.signal d S R) / X.volumeUnit + u.offsetCost d R S := by
  have b :
      (q.circle i).area (fun h => (u.answer i (d i)).ntr - (u.probe i (d i) h).ntr) +
        (q.circle i).area (fun _ => (S.map (u.answer j (d j))).ntr - (u.answer i (d i)).ntr) -
        u.drift d R ≤
      u.signal d S R / X.volumeUnit := by
    unfold drift signal
    focus_sum
    intro h
    linear_combination u.backward R S t d h
  rw [u.bStrip d, Span.area_const,z.G.res_neg,← r] at b
  have e (a) : u.vertical a (d a) = (u.reply a (d a)).ntr - (u.target a).ntr := rfl
  rw [add_div,profile,prize,e,e,u.reply_eq t.1,offsetCost]
  unfold deltaN
  linear_combination b + u.forward R S t d one

section
variable [Tight] (pd : u.Paid)
include pd

variable {Δ : z.G.R}

private theorem drift_bound (m : Marginal R Δ) (n : 0 < Δ) :
    u.drift d R ≼ Δ * q.A₀ ^ 2 := by
  have p : 0 < q.A₀ := by xrtrop only [q.A₀_ok]
  have r : 0 < q.r i := by xrtrop only [q.r_ok i]
  have h : u.drift d R ≼₊ (q.circle i).area (fun _ => Δ * q.A₀) := by
    unfold drift; focus_sum
    intro h
    exact ⟨m ((u.probe_box i _ h).mono (by cash)) (u.probe_paid pd i _ h), by positivity⟩
  rw [Span.area_const,z.G.res_neg,← Sweep.r] at h
  xtrop only [h,q.r_le i,r]

/-- Round-trip inequality if main and partner stars pay both directions. -/
theorem roundtrip (t : q.Tall i j) (one : X.unitView.mass = 1)
    (live : k.Live Δ) (m : Marginal R Δ) (n : Marginal S Δ) :
    ∃ e, e ≼ Δ * q.A₀ ^ 2 ∧
      u.profile d i j + u.prize d R S ≤
        (u.signal d R S + u.signal d S R) / X.volumeUnit + e := by
  refine ⟨_,?_,u.inequality d R S one t⟩
  have echo : (u.answer i (d i)).ntr - (u.answer j (d j)).ntr ≼ Δ * q.A₀ := by
    xrtrop only [((u.portrait pd i (d i)).dist (q.good_f i)).ntr,((u.portrait pd j (d j)).dist (q.good_f j)).ntr,
      live,q.A₀_ok]
  have r (a) : q.r a ≼ q.A₀ := by xrtrop only [q.r_ok a,q.r_le a]
  unfold offsetCost deltaN
  xtrop only [r i,r j,echo,
    u.drift_bound d R pd m (by xrtrop only [live]),
    m ((u.target_box i).mono (q.wall_le i)) (u.target_paid pd i),
    m (u.reply_box i (d i)) (u.reply_paid pd i _),
    n ((u.target_box j).mono (q.wall_le j)) (u.target_paid pd j),
    n (u.answer_inside j (d j)) (u.answer_paid pd j _)]

end

theorem prize_bound : u.prize d R S ≼ q.A₀ ^ 2 := by
  have bound {κC : HX.Sig z.G} {C : HX z.G κC} {V : C.Obj} {P Q : V.Flag} (x : P.box q.A) (y : Q.box q.A) :
      P.nd Q ≼ q.A₀ ∧ P.nd₁ Q ≼ q.A₀ := by
    have m : z.G.Mod q.A := by xtrop only [q.span_ok]
    unfold A₀
    xtrop only [x.nd_sq y m m,P.nd₁_le_nd Q,P.nd₁_nonneg Q]
  have r : q.r i ≼ q.A₀ := by xrtrop only [q.r_ok i,q.r_le i]
  have a := u.reply_box i (d i)
  have b := (u.target_box i).mono (q.wall_le i)
  have c := ((u.target_box j).mono (q.wall_le j)).map S
  unfold prize pendulum
  xtrop only [r, (bound (a.map R) c).1, (bound (b.map R) c).1,
    (bound a b).1, (bound (u.answer_inside i (d i)) a).2]
end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
