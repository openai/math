module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.Strong
public import OAI.NumberTheory.Langlands.HeadMean
public import OAI.NumberTheory.Langlands.Recording.Both
public import OAI.NumberTheory.Langlands.Recording.Record.RecordWeight
public import OAI.NumberTheory.Langlands.Recording.FlexExtension

/-!
# One-pass preservation and guide comparison

Interface for match recording.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord

open Gap Recording

section
variable {I S K : Type} (M : Match I S)

def rep (K : Type) : S → Equiv.Perm (I × K) :=
  fun s => (M.p s).prodCongr (Equiv.refl K)

abbrev labels (K : Type) : Record.Label S (I × K) Bool (Both (I × K)) :=
  Both.label (rep M K)

abbrev Fiber (z : Both (I × K)) := Record.Fiber (labels M K) z

open Classical in
def outMatch (d : K → Bool) (z : Both (I × K)) : Match I (Fiber M z) where
  p a := M.p a.1.1
  A := M.A.filter (fun i => ∀ k, z.left (i,k) = d k)

open Classical in
lemma mem_outMatch (d : K → Bool) (z : Both (I × K)) (i : I) :
    i ∈ (outMatch M d z).A ↔ i ∈ M.A ∧ ∀ k, z.left (i,k) = d k :=
  Finset.mem_filter

lemma agree {z : Both (I × K)} (a : Fiber M z) (i : I) (k : K) :
    z.right (M.p a.1.1 i, k) = z.left (i,k) :=
  Both.agree a (i,k)

variable {C : Ac.{0}} [Tensor C] {A : Room (I × K) C}
  (P : A.PairLayers Bool) (X : S → C)
  [Finite K] [Finite S]

section
variable [Finite I]

abbrev out (z : Both (I × K)) : Fiber M z → C :=
  Record.out X (rep M K) P (labels M K) z

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]

abbrev weight (z : Both (I × K)) :=
  Record.weight X (rep M K) P (labels M K) z

variable {X} (F : Score (Sb (bipro X)))

abbrev grade (z : Both (I × K)) : Score (Sb (bipro (out M P X z))) :=
  Record.grade (rep M K) P (labels M K) F z

open Classical in
/-- Reference values from a fixed but arbitrary order on the input sectors. -/
def guide : S → ℝ :=
  F.headMean (linearOrderOfSTO WellOrderingRel)

/-- Reference conditional on one grade. -/
def conditioned (z : Both (I × K)) : ℝ :=
  ∑ᶠ a, bipro.share (out M P X z) a * guide F a.1.1

def Close (ε : ℝ) : Prop :=
  ∑ z, weight M P X z * ((grade M P F z).nmean - conditioned M P F z)^2 ≤ ε^2

end

variable [Fintype I] [DecidableEq I] [Abel C] [Measured C] [TensorMeasured C]
  [LengthComplete C] {X} (F : Score (Sb (bipro X)))

/-- Output grades where strength is retained on the restricted active set. -/
def good (d : K → Bool) (n : ℕ) (H : ℝ) : Set (Both (I × K)) :=
  {z | Strong (outMatch M d z) (grade M P F z) n H}

end

/-- One-pass preservation and guide comparison. -/
class Law : Prop where
  pass (K : Type) [Finite K] [Nonempty K] {u H : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
      (hH : 1 ≤ H) :
    ∃ η > 0, ∃ H' ≥ H, ∃ c > 0,
      ∀ ε > 0, ∃ δ > 0, ∀ N : ℕ, ∃ n₀ : ℕ,
        ∀ {I S : Type} [Fintype I] [DecidableEq I] [Finite S]
          {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
          [LengthComplete C] [QLinear C] {M : Match I S} {X : S → C}
          {F : Score (Sb (bipro X))} {n : ℕ},
          n₀ ≤ n → SmallBattery C → Strong M F n H →
          ∀ {A : Room (I × K) C} (P : A.PairLayers Bool),
          A.Pos → (∀ i j, (P i j).Valid) →
          A.Test (fun i j => ((P i j).inc false).range) δ N →
          Close M P F ε ∧
          ∀ d : K → Bool,
            (∀ s, ∀ i ∈ M.A, ∀ k,
              |Record.fraction P (i,k) (M.p s i,k) (d k) - u| ≤ η) →
            c ≤ ∑ z, (good M P F d n H').indicator (weight M P X) z

end OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord
