module

public import OAI.NumberTheory.Langlands.Slice
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Prime density consequences of qualitative distribution. -/

public noncomputable section

open Topology Filter Set Multiplicative

namespace OAI.NumberTheory.Langlands

namespace TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Every open set eventually hits a translate of `A` from the horizon. -/
@[expose] def HorizonHits (A : Set (TimeGroup K)) : Prop :=
  ∀ ⦃U : Set (TimeGroup K)⦄, IsOpen U → U.Nonempty →
    ∀ᶠ t : ℝ in atTop, ∃ z ∈ A, (ofAdd (-t), 1) * z ∈ U

variable {A : Set (TimeGroup K)}

lemma HorizonHits.eventually (h : HorizonHits A) {U} {x : TimeGroup K} (hU : U ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in atTop, ∃ z ∈ A, (ofAdd (-t), 1) * z ∈ U :=
  (h isOpen_interior ⟨x, mem_interior_iff_mem_nhds.mpr hU⟩).mono
    fun _ ⟨z, hz, h⟩ => ⟨z, hz, interior_subset h⟩

open scoped Pointwise in
theorem HorizonHits.dense_inv_mul_self [IsTopologicalGroup K] (h : HorizonHits A) :
    Dense (A⁻¹ * A) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro s hs
  have : {p : TimeGroup K × TimeGroup K | p.1⁻¹ * p.2 ∈ s} ∈ 𝓝 (1, x) :=
    (continuous_inv.comp continuous_fst |>.mul continuous_snd).continuousAt (by simpa)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp this
  obtain ⟨t, ⟨z, hz, hzu⟩, y, hy, hyv⟩ := ((h.eventually hu).and (h.eventually hv)).exists
  refine ⟨z⁻¹ * y, ?_, mul_mem_mul (inv_mem_inv.mpr hz) hy⟩
  have h' : _ ∈ s := @huv (_, _) ⟨hzu, hyv⟩
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h'

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem HorizonHits.range_subset_closure_image_of_recurrence (h : HorizonHits A)
    (f : TimeGroup K →ₜ* G)
    (hf : MapClusterPt 1 atTop (fun t : ℝ => f (ofAdd t, 1))) :
    Set.range f ⊆ closure (f '' A) := by
  rintro _ ⟨x, rfl⟩
  rw [mem_closure_iff_nhds]
  intro s hs
  have : {p : G × G | p.1 * p.2 ∈ s} ∈ 𝓝 (1, f x) :=
    continuous_mul.continuousAt (by simpa)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp this
  obtain ⟨t, ht, z, hz, hzv⟩ :=
    ((hf.frequently (eventually_mem_set.mpr hu)).and_eventually
      (h.eventually (f.continuous.continuousAt.preimage_mem_nhds hv))).exists
  refine ⟨f z, ?_, mem_image_of_mem f hz⟩
  have h' : _ ∈ s := @huv (_, _) ⟨ht, show f _ ∈ v from hzv⟩
  have : ((ofAdd t, 1) : TimeGroup K) * (ofAdd (-t), 1) = 1 :=
    Prod.ext (by simp) (by simp)
  rwa [← map_mul, ← mul_assoc, this, one_mul] at h'

theorem HorizonHits.range_subset_closure_image [CompactSpace G] (h : HorizonHits A)
    (f : TimeGroup K →ₜ* G) : Set.range f ⊆ closure (f '' A) := by
  apply h.range_subset_closure_image_of_recurrence f
  apply MapClusterPt.of_comp tendsto_natCast_atTop_atTop
  have he (n : ℕ) :
      f (ofAdd (n : ℝ), 1) = f (ofAdd 1, 1) ^ n := by
    have : ofAdd (n : ℝ) = ofAdd (1 : ℝ) ^ n :=
      congrArg ofAdd (show (n : ℝ) = n • (1 : ℝ) by simp)
    rw [← map_pow, this]
    simp
  simp only [Function.comp_def, he]
  exact mapClusterPt_one_atTop_pow _

end TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} [PrimeDistribution K]

/-- Any set containing a conjugacy class of Frobenii at all but finitely many
degree-one primes enjoys the same qualitative density conclusions. -/
theorem horizonHits_of_frobs {A : Set (ZF K ι)}
    (h : ∀ᶠ v in degreeOne F,
      ∃ z ∈ frobs K ι v, ∀ k : KF K ι, (1, k) * z * (1, k)⁻¹ ∈ A) :
    TimeGroup.HorizonHits A := by
  intro U ho hn
  obtain ⟨x, hx⟩ := hn
  have hc : Continuous (fun p : KF K ι × ZF K ι => (1, p.1) * p.2) := by fun_prop
  have : {p : KF K ι × ZF K ι | (1, p.1) * p.2 ∈ U} ∈ 𝓝 (1, x) :=
    (ho.preimage hc).mem_nhds (by
      change (1 : ZF K ι) * x ∈ U
      rwa [one_mul])
  obtain ⟨S, hS, V, hV, hsv⟩ := mem_nhds_prod_iff.mp this
  have hgood := (PrimeDistribution.small ι hS).filter_mono degreeOne_le_cofinite
  filter_upwards [PrimeDistribution.hits ι isOpen_interior
    ⟨x, mem_interior_iff_mem_nhds.mpr hV⟩ (hgood.and h)] with t ht
  obtain ⟨v, ⟨hg, z, hz, ha⟩, y, hy, hyv⟩ := ht
  obtain ⟨k, e, he, eq⟩ := hg.conjugate hz hy
  have comm : ((ofAdd (-t), 1) : ZF K ι) * (1, e) = (1, e) * (ofAdd (-t), 1) := by simp
  refine ⟨_, ha k, ?_⟩
  rw [eq, ← mul_assoc, comm, mul_assoc]
  exact @hsv (_, _) ⟨he, interior_subset hyv⟩

theorem horizonHits_frobs {S : Set (FinPlace F)} (hS : S ∈ degreeOne F) :
    TimeGroup.HorizonHits (⋃ v ∈ S, frobs K ι v) := by
  intro U ho hn
  filter_upwards [PrimeDistribution.hits ι ho hn hS] with t ht
  obtain ⟨v, hv, z, hz, h⟩ := ht
  exact ⟨z, mem_iUnion₂_of_mem hv hz, h⟩

end OAI.NumberTheory.Langlands
