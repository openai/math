module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaProbe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Sample
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Projection

/-!
# Credit inputs to probe theory

Internal intermediate results: the generic arithmetic properties of
prices needed in the proof.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

variable {R : Arith} {L : ℝ}

namespace Delta

/-- Finite horizon sample. -/
def sample (q : Probe L) (P : PrimePlaces R) (A : R.Bundle) (i : Probe.Index)
    (s : Finset Nat.Primes) (d : Nat.Primes → ℝ) : Sample A.Cut where
  total := (∑ p ∈ s, d p) / q.beta i
  overlap x y :=
    (∑ p ∈ s, R.deg (P.sp p 0 (d p) A x ⊓ P.sp p 0 (d p) A y).obj) / q.beta i

/-- Generic arithmetic inputs for one ambient neutral bundle. -/
structure Credit [LengthComplete R.G] (q : Probe L) (P : PrimePlaces R) (U : Set Nat.Primes)
    (A : R.Bundle) : Prop where
  tariff (i) : ((q.schedule A).tariff i).Regular
  reg : (q.schedule A).Regular
  cheap (x : Probe.Index → A.Cut) (b) : Tendsto (fun i => rk (x i)) q.flt (𝓝 0) →
    q.Affordable A x b → (q.schedule A).Cheap x b
  invoice (k : ℕ) (x : A.Cut) (r : ℝ) : 1 ≤ r →
    Tendsto (fun n => ((q.schedule A).tariff (k, n)).invoice r x) q.innerU (𝓝 (rk x))

  samples (i s d) (hs : ∀ p ∈ s, p ∈ U ∧ 0 < d p) :
    (sample q P A i s d).Good ((q.schedule A).tariff i)
  strict (i s d) (hs : ∀ p ∈ s, p ∈ U ∧ 0 < d p)
      (x y : A.Cut)
      (h : ∀ p ∈ s, P.sp p 0 (d p) A x ≤ P.sp p 0 (d p) A y) :
    (sample q P A i s d).overlap x y = (sample q P A i s d).total * rk x

theorem overlap_comm (q : Probe L) (P : PrimePlaces R) (A : R.Bundle) (i s d)
    (x y : A.Cut) :
    (sample q P A i s d).overlap x y = (sample q P A i s d).overlap y x := by
  simp only [sample, inf_comm]

end Delta
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
