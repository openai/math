module

public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeConsequences
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.TraceBasic

/-!
# Positive twist and arithmetic bound
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

open _root_.Filter

variable [PeriodRings] [GeoAPI] {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}

lemma positive (h : X.Geometric) : ∀ᶠ d in atTop, (X.tate d).Effective := by
  unfold Effective
  rw [eventually_all]
  intro τ
  obtain ⟨b, hb⟩ := (X.ht τ).finite_toSet.bddBelow
  filter_upwards [eventually_ge_atTop (-b)] with d hd i hi
  rw [h.ht_tate] at hi
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
  have : b ≤ j := hb hj
  omega

variable [GoodPrimeConsequences]

lemma normalization (h : X.Geometric) (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ d E β, (X.tate d).IntegralBound ι E β :=
  let ⟨d, hd⟩ := (positive h).exists
  let ⟨E, _, hb⟩ := GoodPrimeConsequences.integralBound (h.tate d) hd ι
  ⟨d, E, _, hb⟩

theorem arithmetic : GeometricArithmetic where
  arithmetic h _ ι :=
    let ⟨_, _, _, hb⟩ := normalization h ι
    ⟨_, _, _, hb.arithmeticBound⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
