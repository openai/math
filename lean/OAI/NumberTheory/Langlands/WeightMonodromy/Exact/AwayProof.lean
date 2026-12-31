module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Tone
public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dual
public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single
public import OAI.NumberTheory.Langlands.WeightMonodromy.JordanEdge
public import OAI.NumberTheory.Langlands.Reconstruct

/-!
# Comparison away from coefficient primes

`dual` closes arithmetic under duality; `away_proof` uses the monodromy
coinvariant test and reconstruction to give the away comparison.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [WeightTheorem]

theorem dual [RecognitionTheorem] [ConstituentFieldTheorem] : ArithmeticDual := by
  apply dual_proof
  intro F _ _ p _ X ι E β x sx b
  obtain ⟨w, hw⟩ := simple_weight x sx b
  exact ⟨_, hw⟩

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
variable [LabelTheorem] [Reconstruction] [SingleAwayTheorem] [Coinvar]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

private lemma away (x : X.TraceOK) (y : Y.TraceOK) (a : X.Arithmetic ι)
    (t : X.SameTrace ι Y ι') (v : FinPlace F) (vx : v.p.val ≠ p) (vy : v.p.val ≠ p') :
    SameWD ι ι' (X.wd v) (Y.wd v) := by
  refine lift_cases (arena_away v vx) (arena_away v vy) ?_ x y a t
  intro A B x y sx sy E β bx by' t
  obtain ⟨hd, w, wx, wy⟩ := chord x sx bx y t
  have ax := SingleAwayTheorem.away x wx (retune bx wx) v vx
  have ay := SingleAwayTheorem.away y wy (retune by' wy) v vy
  exact Reconstruction.compare ax.pure ay.pure
    (fun g _ => Coinvar.match_jordan x sx y sy hd bx t v vx vy g)

theorem away_proof : AwayComparison where
  compare := away
  rational x a tf v vx :=
    tf.rationalWD (fun _ t => away x x a t v vx vx)

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
