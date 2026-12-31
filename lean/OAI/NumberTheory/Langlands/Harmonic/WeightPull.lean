module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Sigma
public import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context

/-!
# Leg substitutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands LinearAlgebra.Langlands

open FundamentalCurve.Context CategoryTheory HeckeLFunctions

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {l m n : ℕ} (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)

/-- Form pullback across a substitution. -/
def pullLegs : Legs n H →L[ℂ] Legs m H :=
  ∑ i : Fin n, (Legs.single ℂ (s.label i).leg).comp ((H.pull (s.label i).z).comp (Legs.proj ℂ i))

lemma pullLegs_apply (x) : H.pullLegs s x =
    ∑ i : Fin n, Legs.single ℂ (s.label i).leg (H.pull (s.label i).z (x i)) := by
  simp [pullLegs]

@[simp] lemma pullLegs_single (i : Fin n) (x) :
    H.pullLegs s (Legs.single ℂ i x) =
      Legs.single ℂ (s.label i).leg (H.pull (s.label i).z x) := by
  simp [pullLegs_apply,Legs.single_apply,apply_ite]

lemma legQuat_J_single (i : Fin n) (x) :
    (legQuat H.quat n).J (Legs.single ℂ i x) = Legs.single ℂ i (H.quat.J x) := by
  ext j; by_cases h : j = i <;> simp [legQuat_J, Legs.single_apply,h]

lemma pullLegs_J (x) :
    H.pullLegs s ((legQuat H.quat n).J x) =
      (legQuat H.quat m).J (H.pullLegs s x) := by
  simp [pullLegs_apply,legQuat_J,legQuat_J_single,pull_J]

variable (t : free (TimeGroup K) l ⟶ free (TimeGroup K) m)

lemma pullLegs_id :
    H.pullLegs (𝟙 (free (TimeGroup K) n)) = .id _ _ :=
  ContinuousLinearMap.ext fun x => by simp [pullLegs_apply,Legs.sum_single]

lemma pullLegs_comp :
    H.pullLegs (t ≫ s) = (H.pullLegs t).comp (H.pullLegs s) :=
  ContinuousLinearMap.ext fun x => by
    rw [← Legs.sum_single ℂ x]
    simp [pull_mul]

def pullTens : Tens n H →L[ℝ] Tens m H :=
  PSquare.map ((H.pullLegs s).restrictScalars ℝ)

lemma pullTens_mul (x y) :
    H.pullTens s (PSquare.mul ℝ x y) = PSquare.mul ℝ (H.pullLegs s x) (H.pullLegs s y) :=
  PSquare.map_mul ..

lemma pullTens_id :
    H.pullTens (𝟙 (free (TimeGroup K) n)) = .id _ _ := by
  rw [pullTens,pullLegs_id]; exact PSquare.map_id

lemma pullTens_comp :
    H.pullTens (t ≫ s) = (H.pullTens t).comp (H.pullTens s) := by
  unfold pullTens
  rw [pullLegs_comp,← PSquare.map_comp]
  rfl

def pullTensC : Complexif (Tens n H) →L[ℂ] Complexif (Tens m H) :=
  Complexif.mapL (H.pullTens s)

lemma pullTensC_re (x) : (H.pullTensC s x).re = H.pullTens s x.re := rfl
lemma pullTensC_im (x) : (H.pullTensC s x).im = H.pullTens s x.im := rfl

lemma pullTensC_id :
    H.pullTensC (𝟙 (free (TimeGroup K) n)) = .id _ _ := by
  rw [pullTensC,pullTens_id]; rfl

lemma pullTensC_comp :
    H.pullTensC (t ≫ s) = (H.pullTensC t).comp (H.pullTensC s) := by
  rw [pullTensC,pullTens_comp]; rfl

lemma pullTensC_conj (x) :
    H.pullTensC s (Complexif.conj x) = Complexif.conj (H.pullTensC s x) := by
  apply Complexif.ext <;> simp [pullTensC_re,pullTensC_im]

lemma pullTensC_sigma (x y) :
    H.pullTensC s ((legQuat H.quat n).sigma x y) =
      (legQuat H.quat m).sigma (H.pullLegs s x) (H.pullLegs s y) :=
  (QuatStr.sigma_map _ _ (H.pullLegs s) (H.pullLegs_J s) x y).symm

end OAI.NumberTheory.Langlands.Harmonic
