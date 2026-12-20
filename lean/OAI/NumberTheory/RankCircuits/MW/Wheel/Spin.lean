/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Wheel.Sale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Assembly
open Tango hiding Panel
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Real (exp)
open Tango.Panel (straight)
open Basin

theorem gate_univ : P.gate (standard Finset.univ) = P.mark := by
  rw [← P.gate_positive]; congr 1; funext i; simp [standard,signed]

private theorem algebra {n t h p d e : ℝ} (tp : 0 < t) (pp : 0 < p)
    (bound : (t^2*(n*(n+2)) + d - e)/2 - d/2 ≤ t*(h-n)) :
    p*n*(1+(n+2)*t/2) ≤ p*h + p/(2*t)*e := by
  have s : n*(1+(n+2)*t/2) - h ≤ e/(2*t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [bound]
  cash only [mul_le_mul_of_nonneg_left s pp.le]

namespace Lit
variable {P} {c : ℝˢ} {Y : Panel ι → S.V.Flag} (l : P.Lit c Y)
include l

/-- Full mark Moreau lower bound on scalar vertical charge ray. -/
theorem ray (pos : 0 < P.ρ) {k} (r : Lets S c Y k) (a b x : ℝ) {t} (tp : 0 < t) :
    S.Moreau (P.stake (Y (spin a b x t))) (P.ρ*exp (b+x)/(2*t))
      (P.ρ*exp (b+x)*Fintype.card ι*(1+(Fintype.card ι+2 : ℝ)*t/2)) := by
  have p := mul_pos pos (Real.exp_pos (b+x))
  let B := l.basin p
  let f := P.fair (B:=B) rfl (Real.exp_pos (b+x))
  let w := (l.surf p).wheel b x f r
  rw [← ring_spin]

  refine moreau (X:=l.map p _) (div_pos p (by positivity)) ?_
  intro Z h paid
  rw [← P.gate_univ] at paid
  have low := w.tango Finset.univ a t tp Z h paid
  rw [br,(w.panel straight).iso,speed_flow,Finset.card_univ] at low
  rw [dist_comm]
  exact algebra tp p low
