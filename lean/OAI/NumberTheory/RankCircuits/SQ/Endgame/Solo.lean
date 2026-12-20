/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Tests

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable (t : Tableau k I)


def oneBoard (i : I) : Board z Unit := ⟨fun _ => t.s i,fun _ => t.d i,fun _ => t.p i⟩

theorem oneAlignment {X xa x} (h : t.Alignment k t.m t.a X xa x) (i) :
    (t.oneBoard i).Alignment k t.m t.a X xa (fun _ => x i) :=
  ⟨h.box,h.anchorBox,(fun _ => h.mainBox i),h.anchor,(fun _ => h.main i),h.height,
    (fun _ => h.cost i),(fun _ => h.pool i)⟩

def solo (i : I) : Tableau k Unit where
  toBoard := t.oneBoard i
  m := t.m
  ε := t.ε
  lam := t.lam
  b := t.b
  τ := t.τ
  a := t.a
  X := t.X
  Y := t.Y
  xa := t.xa
  ya := t.ya
  x _ := t.x i
  y _ := t.y i
  pay := t.pay
  valid := {
    weather := t.valid.weather
    anchor := t.valid.anchor
    fair := {
      freq _ := t.valid.fair.freq i
      broad _ := t.valid.fair.broad i
      thickness _ := t.valid.fair.thickness i
      apart := fun _ _ h => (h (Subsingleton.elim ..)).elim
      radius _ := t.valid.fair.radius i
      active _ := t.valid.fair.active i }
    clear := fun _ => t.valid.clear i
    cross _ := t.valid.cross i
    first := t.oneAlignment t.valid.first i
    second := t.oneAlignment t.valid.second i
    prox := t.valid.prox }

variable {t} {i : I} {R : t.Flag i}

/-- Reference predicate is completely local; independent of the other mains. -/
theorem Reference.solo (h : t.Reference i R) :
    (t.solo i).References (fun _ => R) :=
  fun _ => ⟨h.grid,h.minimizes⟩

variable [Soundness] [Tight]

theorem Reference.single (h : t.Reference i R) (T) (n : T.Nudged R (t.d i / 3)) :
    t.score k t.ε t.lam i (t.x i) R T ≤ₐ[2] t.τ + 1000 * t.blemish k t.ε i := by
  have test : (t.solo i).Tests (fun _ => T) (fun _ => R) := fun _ => n
  have e := test.coarse h.solo
  simp only [net,J,H,V,Fintype.sum_unique] at e
  change t.gain i T R ≲[t.ε ^ 2]
    t.τ*t.ε ^ 2 + 2*t.blot i + 15 * (t.hw i*t.d i) * (t.vw i*t.d i) at e
  have b : t.gain i T R ≲[t.ε ^ 2] t.τ*t.ε ^ 2 + 1000*t.blot i := by
    xtrop +cash only [e,t.blot_lower i]
  rw [score_eq,Board.blemish,← blot]
  xtrop +cash only [b]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
