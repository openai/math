module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Steps
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.DisjointCover

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Steps

open Topology

public theorem profinite {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (f : C(X,ℂ)) : f ∈ Steps X := by
  rw [mem_iff, Metric.mem_closure_iff]
  intro ε hε
  have h : {p : ℂ × ℂ | dist p.1 p.2 < ε} ∈ nhdsSet (Set.diagonal ℂ) := by
    apply (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhdsSet.mpr
    rintro ⟨x,y⟩ (rfl : x = y)
    simpa
  obtain ⟨n,g,k,c,b⟩ := f.exists_finite_approximation_of_mem_nhds_diagonal h
  have lc : IsLocallyConstant g := fun _ => (isOpen_discrete _).preimage c
  exact ⟨⟨_,(lc.comp k).continuous⟩,lc.comp k, (ContinuousMap.dist_lt_iff hε).mpr b⟩

open PrimeSpectrum

variable {R : Type*} [CommRing R] [Ring.KrullDimLE 0 R]

public theorem totallySeparated_spec : TotallySeparatedSpace (PrimeSpectrum R) := by
  have eq {x y : PrimeSpectrum R} (h : x ≤ y) : x = y :=
    PrimeSpectrum.ext ((Ring.krullDimLE_zero_iff.mp inferInstance _ x.isPrime).eq_of_le
      y.isPrime.ne_top h)
  constructor
  intro x _ y _ ne
  obtain ⟨r,hry,hrx⟩ : ∃ r ∈ y.asIdeal, r ∉ x.asIdeal := by
    by_contra! sub
    exact ne.symm (eq (show y.asIdeal ≤ x.asIdeal from fun _ => sub _))
  let U : Set (PrimeSpectrum R) := basicOpen r
  have hu : IsClosed U := by
    rw [show U = _ from (localization_away_comap_range (Localization.Away r) r).symm]
    apply isClosed_range_of_stableUnderSpecialization
    intro a b h
    rw [eq ((le_iff_specializes _ _).mpr h)]
    exact id
  exact ⟨U, Uᶜ, (basicOpen _).2, hu.isOpen_compl, hrx, fun h => h hry,
    (Set.union_compl_self U).symm.subset, disjoint_compl_right⟩

public theorem krull_zero (f : C(PrimeSpectrum R, ℂ)) : f ∈ Steps (PrimeSpectrum R) := by
  have : TotallySeparatedSpace (PrimeSpectrum R) := totallySeparated_spec
  exact profinite f

end OAI.NumberTheory.Langlands.FundamentalCurve.Steps
