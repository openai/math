module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit.Shift
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs
import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull

/-! # Routing vectors and tensors -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Analysis.Langlands

open CategoryTheory HeckeLFunctions TimeGroup

variable {k : Type} [Field k] {n m : ℕ} {K L : Kit k}

namespace Kit

/-- Harmonic legs. -/
abbrev V (K : Kit k) (n : ℕ) := Legs n K.H

/-- Symmetric tensors. -/
abbrev T (K : Kit k) (n : ℕ) := Tens n K.H

end Kit

namespace Route

variable (r : Route K L n m)

/-- Harmonic transport of a single leg vector. -/
def pull (i : Fin n) : K.H →L[ℝ] L.H :=
  (r.includeH.toContinuousLinearMap.comp (K.H.pull (r.z i))).restrictScalars ℝ

theorem pull_apply (i) (x) : r.pull i x = r.includeH (K.H.pull (r.z i) x) := rfl

theorem pull_norm_sq (i) (x) : ‖r.pull i x‖ ^ 2 = scale (r.z i) * ‖x‖ ^ 2 := by
  rw [pull_apply, LinearIsometry.norm_map, Harmonic.norm_pull, mul_pow, pow_two (Real.exp _),
    ← Real.exp_add, add_halves]
  rfl

/-- Pull on harmonic legs. -/
def pullV : K.V n →L[ℝ] L.V m :=
  ∑ i, Legs.single ℝ (r.leg i) ∘L r.pull i ∘L Legs.proj ℝ i

theorem pullV_eq (x) :
    r.pullV x = ∑ i, Legs.single ℝ (r.leg i) (r.pull i (x i)) := by
  simp only [pullV, sum_apply, ContinuousLinearMap.comp_apply, Legs.proj_apply]

theorem pullV_single (i) (x) :
    r.pullV (Legs.single ℝ i x) = Legs.single ℝ (r.leg i) (r.pull i x) := by
  simp [pullV_eq, Legs.single_apply, apply_ite]

/-- Pull on tensors. -/
def pullT : K.T n →L[ℝ] L.T m :=
  PSquare.map r.pullV

theorem pullT_mul (x y) :
    r.pullT (PSquare.mul ℝ x y) = PSquare.mul ℝ (r.pullV x) (r.pullV y) :=
  PSquare.map_mul ..

end Route

namespace Kit

variable (K) (u : (K.ord m).c ⟶ (K.ord n).c)

theorem route_pull (i) (x) : (K.route u).pull i x = K.H.pull (u.label i).z x := rfl

theorem route_pullV (x) :
    (K.route u).pullV x = ∑ i, Legs.single ℝ (u.label i).leg (K.H.pull (u.label i).z (x i)) :=
  (K.route u).pullV_eq x

theorem id_pullV (x : K.V n) : (K.route (𝟙 _)).pullV x = x := by
  simp [route_pullV, Legs.sum_single]

theorem id_pullT (x : K.T n) : (K.route (𝟙 _)).pullT x = x := by
  have : (K.route (𝟙 (K.ord n).c)).pullV = .id ℝ _ :=
    ContinuousLinearMap.ext fun _ => id_pullV ..
  rw [Route.pullT, this, PSquare.map_id]
  rfl

end Kit
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
