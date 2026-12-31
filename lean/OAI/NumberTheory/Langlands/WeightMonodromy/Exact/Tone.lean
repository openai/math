module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.FRep.ArithmeticMatch
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.FRep.TensorBasic
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Matching good weights of simples

The common weight readout we use after reducing to simple matches with integral
bounds. Also `retune`: the growth rate can then be retaken as half the weight,
by summing rather than testing eigenvalues.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open Langlands

open Langlands.FRep

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

lemma simple_weight [WeightTheorem]
    (x : X.TraceOK) (sx : X.Simple) (b : X.IntegralBound ι E β) : ∃ w : ℕ, X.GoodWeight w :=
  let ⟨w, hw, _⟩ := (WeightTheorem.weighted x b.arithmeticBound).simple sx (.refl _)
  ⟨w, hw⟩

lemma chord [LabelTheorem] [WeightTheorem]
    (x : X.TraceOK) (sx : X.Simple) (b : X.IntegralBound ι E β)
    (y : Y.TraceOK) (t : X.SameTrace ι Y ι') :
    X.dim = Y.dim ∧ ∃ w : ℕ, X.GoodWeight w ∧ Y.GoodWeight w := by
  obtain ⟨w, wx⟩ := simple_weight x sx b
  have m := (b.arithmetic.tensorMatch x y t).matches_self
  exact ⟨m.dim, w, wx, (goodWeight_iff_of_sameRoots m.roots).mp wx⟩

lemma retune (b : X.IntegralBound ι E β) {w : ℕ} (h : X.GoodWeight w) :
    X.IntegralBound ι E ((w : ℝ) / 2) := by
  obtain ⟨_, _, hb⟩ := b.bound
  refine ⟨b.finite, by positivity, X.dim, by positivity, ?_⟩
  filter_upwards [hb, h.degreeOne] with v hb hw
  obtain ⟨z, hz, he, hi, _⟩ := hb
  refine ⟨z, hz, he, hi, ?_⟩
  rw [← allNormLe_map_iff ι, ← he]
  simpa using bound_aFrobTrace_of_roots fun x hx => (hw x hx).le

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
