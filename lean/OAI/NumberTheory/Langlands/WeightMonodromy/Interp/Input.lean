module

public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Effective integral input for arithmetic interpolation (Paper 7)

Arithmetic data of the kind used in G:split, without restricting to split primes. We
will apply the common tile/packing arithmetic (see `OAI.ArithmeticGeometry.Langlands.Pack.Padic`) to
the power-sum sequence `Input.s` of traces over ℚ_[ℓ].
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open ArithmeticGeometry.Langlands

/-- Chosen arithmetic Frobenius. -/
def fr (p : Nat.Primes) : AbsGal ℚ :=
  (FinPlace.ratEquiv.symm p).aFrob

/-- Effective integral input. -/
structure Input [PeriodRings] (ℓ : ℕ) [Fact ℓ.Prime] where
  /-- Row and column indices. -/
  ι : Type
  [fin : Fintype ι]
  [ne : Nonempty ι]
  [dec : DecidableEq ι]
  ρ : ZpMatRep ℓ (AbsGal ℚ) ι
  geom : ρ.barRep.Geometric
  eff : ρ.barRep.Effective
  good : Set Nat.Primes
  cofinite : good ∈ Filter.cofinite
  good_place {p} : p ∈ good → ρ.barRep.Good (FinPlace.ratEquiv.symm p)

namespace Input

attribute [instance] fin ne dec

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime] (X : Input ℓ)

open Classical in
/-- Power-sum sequence at good primes, zero at excluded primes. -/
def a (p : Nat.Primes) (j : ℕ) : ℤ_[ℓ] :=
  if p ∈ X.good then (X.ρ (fr p ^ j)).trace else 0

/-- Power-sum sequence as ℚ_[ℓ]-valued. -/
def s (p : Nat.Primes) (j : ℕ) : ℚ_[ℓ] := X.a p j

lemma a_of_mem {p} (hp : p ∈ X.good) (j : ℕ) :
    X.a p j = (X.ρ (fr p ^ j)).trace := ite_eq_left hp

lemma a_of_notMem {p} (hp : p ∉ X.good) (j : ℕ) : X.a p j = 0 := ite_eq_right hp

lemma a_red {p} (hp : p ∈ X.good) (m j : ℕ) :
    PadicInt.toZModPow m (X.a p j) = (X.ρ.red m (fr p ^ j)).trace := by
  simp [X.a_of_mem hp, ZpMatRep.red_apply, Matrix.trace]

lemma s_of_notMem {p} (hp : p ∉ X.good) (j : ℕ) : X.s p j = 0 := by
  rw [s, X.a_of_notMem hp]; rfl

lemma norm_s_le (p) (j : ℕ) : ‖X.s p j‖ ≤ 1 := (X.a p j).property

lemma prime_ne {p} (hp : p ∈ X.good) : p.val ≠ ℓ := by
  simpa only [FinPlace.p_ratEquiv_symm] using (X.good_place hp).1

end Input
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
