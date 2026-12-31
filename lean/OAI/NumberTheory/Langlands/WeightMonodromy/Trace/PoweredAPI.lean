module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.SampleSet
public import OAI.NumberTheory.Langlands.WDSize

/-!
# Powered rows input to recognition

Outcome needed from the single-coefficient comparison with shifts and late heights.
Only algebraicity and bounds, not field of definition: the latter uses repeated rank
comparisons. The recurrence polynomial is read as the minimal polynomial of the
translation operator.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open _root_.Filter Asymptotics

/-- Arithmetic sample data for rows, including the gaps needed for recognition. -/
structure PowerSample {E K : Type} [Field E] [NumberField E] [NormedField K]
    (i : E →+* K) (R : Rows (AbsGal ℚ) K) (β : ℝ) where
  S : Set (FinPlace ℚ)
  u : ℕ → ℝ
  t : FinPlace ℚ → E
  m : FinPlace ℚ → ℕ
  C : ℝ
  sample : SampleSet S u
  mono : Monotone u
  gap : (fun j => u (j + 1)) =o[atTop] (fun j => u j ^ 2)
  good : ∀ v ∈ S, R.rep.UnramifiedAt v
  coeff : ∀ v ∈ S, R.coeff v.aFrob = i (t v)
  integral : ∀ v ∈ S, IsIntegral ℤ (m v * t v)
  norm : ∀ v ∈ S, AllNormLe (t v) (C * (v.q : ℝ) ^ β)
  m_pos : ∀ v ∈ S, 0 < m v
  little : (fun v => Real.log (m v)) =o[cofinite ⊓ 𝓟 S] (fun v => Real.log v.q)
  C_pos : 0 < C

/-- Power bounds at every unramified place. -/
structure Powered : Prop where
  bound {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K]
      [LocalFld K] [IsUltrametricDist K] {i : E →+* K} (hi : DenseRange i)
      {R : Rows (AbsGal ℚ) K} (hr : R.rep.FinitelyRamified)
      {β : ℝ} (hβ : 0 ≤ β) (s : PowerSample i R β)
      {v : FinPlace ℚ} (hv : R.rep.UnramifiedAt v)
      {L : Type} [Field L] [CharZero L] (j : K →+* L) {x : L}
      (hx : ((minpoly K (R.act v.aFrob)).map j).IsRoot x) :
    IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ β)

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
