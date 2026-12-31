module

public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.Displacement
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.PrimeLie

/-!
# Good primes and chosen Frobenius motions at Lie quotients
-/

public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- One place point over each finite prime. -/
def primeSample (p : Nat.Primes) : PlacePt K :=
  (PlacePt.place_surjective K (.id ℚ) (FinPlace.ratEquiv.symm p)).choose

@[simp] lemma rational_primeSample (p : Nat.Primes) :
    (primeSample K p).rational = FinPlace.ratEquiv.symm p :=
  (PlacePt.place_surjective K (.id ℚ) (FinPlace.ratEquiv.symm p)).choose_spec

namespace LieQuotient

variable {K} {p : Nat.Primes} {q r : LieQuotient K}

/-- The prime is good for this level. -/
@[expose] def Good (q : LieQuotient K) (p : Nat.Primes) : Prop :=
  goodPrime K (FinPlace.ratEquiv.symm p) {k | q.proj k = 1}

lemma good_iff : q.Good p ↔ goodPrime K (FinPlace.ratEquiv.symm p) q.kernel := by
  simp [Good, goodPrime, proj_eq_one]

lemma Good.mono (hg : q.Good p) (h : r ≤ q) : r.Good p := by
  rw [good_iff] at *
  exact fun x hx k hk ↦ le_iff.mp h (hg x hx k hk)

@[simp] lemma good_sup : (q ⊔ r).Good p ↔ q.Good p ∧ r.Good p := by
  refine ⟨fun h ↦ ⟨h.mono le_sup_left, h.mono le_sup_right⟩, ?_⟩
  rw [good_iff, good_iff, good_iff, kernel_sup]
  exact fun h x hx k hk ↦ ⟨h.1 x hx k hk, h.2 x hx k hk⟩

lemma eventually_good [PrimeDistribution K] (q : LieQuotient K) :
    ∀ᶠ p in cofinite, q.Good p :=
  FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually (eventually_goodPrime_ker q.proj)

/-- One choice of projected displacement, using a common point across levels. -/
@[expose] def stageFrob (q : LieQuotient K) (p : Nat.Primes) : q.G :=
  q.proj (primeSample K p).displacement

@[simp] lemma projOfLE_stageFrob (h : q ≤ r) :
    projOfLE h (r.stageFrob p) = q.stageFrob p := projOfLE_proj h _

lemma Good.isConj_stageFrob (hg : q.Good p)
    {x : PlacePt K} (hx : x.rational = FinPlace.ratEquiv.symm p) :
    IsConj (q.stageFrob p) (q.proj x.displacement) := by
  obtain ⟨z, rfl⟩ := ((primeSample K p).rational_eq x).mp (by simp [hx])
  rw [goodPrime.displacement_smul hg (rational_primeSample K p)]
  exact isConj_iff.mpr ⟨_, rfl⟩

end LieQuotient
end OAI.NumberTheory.Langlands
