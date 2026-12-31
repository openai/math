module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Cohomology
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Attainment
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tune
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ordinary
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.ChoirProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FramePositive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open Pairing Sites Forms HeckeLFunctions ED
open scoped ED.Standard Forms.Actual FCScalar

attribute [local instance] HaveCompact.proved HaveLevelScores.proved HaveHarmonic.proved

private theorem prices {k : Type} [Field k] [Points k] [Points.HeightAPI k]
    [Points.AccessAPI k] {K : Kit k} {m : Metering K} {n : ℕ} [NeZero n]
    (h : m.Enabled) (b : Bunch K.G.Z n) : Prices m b := by
  have f := h.fresh b
  refine ⟨h.valid, f.flat, ?_⟩
  intro x ε hx
  let d : Deco (K.A b) :=
    ⟨⊤, fun _ _ => trivial, fun _ _ => True, fun _ _ _ _ => trivial, False⟩
  obtain ⟨D,hD,bnd⟩ := (K.full b).ordinary_tensor d f h.valid x hx
  exact ⟨D,hD,bnd.perp⟩

variable {B : Base} [B.Valid]

section

variable (T : Tower B) [T.Valid]

local notation "lvl " t:max => (full (T := t))

@[expose] public def ActualAttainment : Prop :=
  ∀ (P : Permission (lvl T).ground.Z)
    (t : Tens P.n T.height) (h : Profiles P)
    (_ : wtT T.harmonic.quat t = wtP (lvl T).harmonic (lvl T).divDeg P h),
  Attained t h

public theorem attained_actual : ActualAttainment T := by
  intro P t h hw
  have c := T.choral
  obtain ⟨o⟩ := c.encore.retained
  have s := (c.power o).plays.curve
  have ok := s.orders.powerOK false true P
  have : (orders P).Law := ok.law
  have : NeZero P.n := ⟨P.pos.ne'⟩
  exact attain_spine T.heightSpectrum.toCoherentHeight s.enabled.valid ok.gates
    s.sees (prices s.enabled _) ((c.lights P t h).mpr hw)

end

open scoped InnerProductSpace
open ArithmeticIntersections Arith

/-- Reading 'Pitch' of the leaf at the original family, before widening
and neutral amplification. -/
public theorem pitch_formula {T : Tower B}
    {d : Type} [Fintype d] {L M : T.Level}
    {m : BasedMap (M.horiz false).F (L.horiz false).F} (hm : M.D.sub.IsInclusion L.D.sub m)
    {A : Diagram d M.H.B} (ha : M.hScalar.Horizontal A)
    {Z : L.H.B} (hz : 0 < brank Z)
    (x : d → GaussRat) (v : L.height) :
    L.rowDefect ((A.post m.bundleAF).post (tRight Z)) x v =
      (bdeg (A (Width.sq x)) - bdeg (A 0)) / brank (A 0) + ‖v.val‖ ^ 2 -
      2 * (⟪v.val, B.heightScalar.vec (M.realDiagram A) (GaussRat.toComplex ∘ x)⟫_ℂ).re := by
  have hs : B.heightScalar.Valid := ⟨B.scalar_add, B.scalar_mul, B.scalar_one⟩
  let := ResolutionAPI.proved_false
  let := BasedUniqueAPI.proved
  have e := cost_eq hs hm ha x v
  have hv := wide_horizontal (m := m) hs ha
  simpa [rowDefect, hv.gram_spect (L.D.sub.scalar_valid hs _) hz, L.spect_real hs hv hz,
    ha.gram_diag (M.D.sub.scalar_valid hs _)] using e

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
