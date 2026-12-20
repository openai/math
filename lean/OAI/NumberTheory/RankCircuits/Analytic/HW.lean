module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Continue
public import OAI.NumberTheory.RankCircuits.Window.End.Large

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window Filter

/-- Runs cell tests for each environment, on some cofinite set avoiding
an arbitrary finite initial segment or exceptions. -/
def Tests : Prop :=
  ∀ e : EC.Env, ∀ r : ℕ, (r = 0 ∨ r = e.r ∧ e.Untwisted) →
    ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧ CellTests S e.θ e.flip r

private lemma traceAngle (e : EC.Env) (p : Nat.Primes) (hp : 4 < p.val)
    (a : ℤ) (ha : 2 * Real.sqrt p.val * Real.cos (e.angle p) = a) :
    TraceAngle p (e.θ p) := by
  refine ⟨hp, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  unfold EC.Base.angle at ha
  split at ha
  · rw [Real.cos_add_pi, mul_neg] at ha
    exact ⟨-a, by push_cast; rw [← ha, neg_neg]⟩
  · exact ⟨a,ha⟩

theorem arithmetic_of_window (hp : PNT.Effective) (hec : EC.Existence) (hw : Tests) :
    Arithmetic := by
  intro E hE
  suffices h : Radial E from ⟨h.rankBound,h.ellipticRH,h⟩
  rw [radial_iff_separate]
  intro r hr
  obtain ⟨e,he,h⟩ := exists_env hec E r hr

  let T := {p | Nice E p (e.angle p) ∧ TraceAngle p (e.θ p)}
  have hT : T ∈ cofinite := by
    filter_upwards [h, eventually_large 4] with p hp h4
    obtain ⟨hn,a,ha⟩ := hp
    exact ⟨hn, traceAngle e p h4 a ha⟩
  obtain ⟨S,hs,hS,ht⟩ := hw e r he T hT
  have hk : RadialScores S e.angle r :=
    ht.radial hS (fun p hp => (hs hp).2) (kernelFacts hp hS)
  exact continued_scores hS hk (fun p hp => (hs hp).1)

end OAI.NumberTheory.RankCircuits.HW
