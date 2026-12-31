module

public import OAI.NumberTheory.Langlands.MotionPoint
public import OAI.NumberTheory.Langlands.DegreeOne

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Union of time slices of stabilizers over a place. -/
def placeSlice (v : Place F) (t : ℝ) : Set (ZF K ι) :=
  {z | z.1.toAdd = t ∧ ∃ x : PlacePt K, x.place ι = v ∧ z ∈ x.DF ι}

/-- Frobenius set over a finite place. -/
def frobs (v : FinPlace F) : Set (ZF K ι) :=
  placeSlice K ι v (Real.log v.q)

/-- `S` contains the time-zero stabilizers above this place.
We speak of "good" at levels where `S` is the kernel. -/
def goodAt (v : FinPlace F) (S : Set (KF K ι)) : Prop :=
  ∀ x : PlacePt K, x.place ι = v → ∀ k : KF K ι, (1, k) ∈ x.DF ι → k ∈ S

/-- `S` contains the absolute time-zero stabilizers at this prime. -/
def goodPrime (p : FinPlace ℚ) (S : Set K) : Prop :=
  ∀ x : PlacePt K, x.rational = p → ∀ k : K, (1, k) ∈ x.D → k ∈ S

/-- Qualitative prime distribution.

* Time-zero stabilizers shrink along the primes.
* Any open window hits Frobenii in all sufficiently far translates. This
  holds even restricting to degree-one primes minus a finite set. -/
class PrimeDistribution : Prop where
  small {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {U : Set (KF K ι)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, goodAt K ι v U
  hits {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {U : Set (ZF K ι)} (ho : IsOpen U) (hn : U.Nonempty)
    {S : Set (FinPlace F)} (hS : S ∈ degreeOne F) :
    ∀ᶠ t : ℝ in atTop, ∃ v ∈ S, ∃ z ∈ frobs K ι v,
      (Multiplicative.ofAdd (-t), 1) * z ∈ U

lemma mem_placeSlice (z) (v : Place F) (t) :
    z ∈ placeSlice K ι v t ↔
      z.1.toAdd = t ∧ ∃ x : PlacePt K, x.place ι = v ∧ z ∈ x.DF ι := Iff.rfl

lemma mem_frobs (z) (v : FinPlace F) :
    z ∈ frobs K ι v ↔
      z.1.toAdd = Real.log v.q ∧ ∃ x : PlacePt K, x.place ι = v ∧ z ∈ x.DF ι := Iff.rfl

theorem nonempty_placeSlice (v : Place F) (t) :
    (placeSlice K ι v t).Nonempty ↔ t ∈ v.times := by
  constructor
  · rintro ⟨z, rfl, x, rfl, h⟩
    exact (x.place_times ι _).mpr ⟨z, h, rfl⟩
  · intro ht
    obtain ⟨x, rfl⟩ := PlacePt.place_surjective K ι v
    obtain ⟨z, hz, rfl⟩ := (x.place_times ι _).mp ht
    exact ⟨z, rfl, x, rfl, hz⟩

theorem nonempty_frobs (v : FinPlace F) : (frobs K ι v).Nonempty :=
  (nonempty_placeSlice K ι v _).mpr v.toPlace.period_mem_times

end OAI.NumberTheory.Langlands
