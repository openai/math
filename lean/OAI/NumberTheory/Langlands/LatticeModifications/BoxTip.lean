module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Score adjustment

Subtract a fixed vector of scores on a station.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

namespace Schedule
variable {Leg : Type} {c : ClockData Leg} (s : Schedule c) (g g' : Badge → ℝ)

def tip : Schedule c :=
  { s with score := s.score - g }

lemma tip_score : (s.tip g).score = s.score - g := rfl

lemma tip_weight (A : Badges) :
    (s.tip g).weight A = s.weight A * Real.exp (∑ b ∈ A, g b) := by
  simp only [weight, tip_score, Pi.sub_apply, Finset.sum_sub_distrib, ← Real.exp_add]
  congr 1
  abel

lemma tip_sigma [Fintype Leg] (A : Badges) :
    (s.tip g).sigma A = s.sigma A * Real.exp (∑ b ∈ A, g b) := by
  rw [sigma, sigma, tip_weight, mul_div_right_comm]
  rfl

lemma tip_zero : s.tip 0 = s := by simp [tip]
lemma tip_tip : (s.tip g).tip g' = s.tip (g+g') := by
  simp [tip, sub_sub]

lemma Limit.tip {I : Type*} {U : UFrame I} {A : Badges} {t : I → Schedule c} {s : Schedule c}
    (h : Limit U A t s) :
    Limit U A (fun i => (t i).tip g) (s.tip g) :=
  ⟨h.side, h.color, h.reference, fun b hb => (h.score b hb).sub_const (g b)⟩

end Schedule

namespace Station
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  (r : Station I l y) (g g' : Badge → ℝ)

def tip : Station I l y :=
  { r with s := fun i => (r.s i).tip g, s0 := r.s0.tip g }

lemma tip_zero : r.tip 0 = r := by simp [tip, Schedule.tip_zero]
lemma tip_tip : (r.tip g).tip g' = r.tip (g+g') := by simp [tip, Schedule.tip_tip]

lemma Valid.tip {r : Station I l y} {A} (h : r.Valid U A) :
    (r.tip g).Valid U A :=
  ⟨h.legal, h.standard, h.v, h.strict, h.s.tip g, h.flight⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
