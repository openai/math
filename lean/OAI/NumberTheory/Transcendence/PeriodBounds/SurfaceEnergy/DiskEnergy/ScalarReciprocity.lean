module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ScalarEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryEnergy

/-!
# Scalar identities and reciprocity

Green identity from WeakCalculus, and fee characterization in §C.
Reciprocity from the polarized identity yields linearity of the scalar
influx very shortly. Does not require purity for the real line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open WeakCalculus

variable {ι : Type} {P : ι → Port S}
  [IsSurface S] [CompactSpace S] [MeromorphicJets.ImmersionExistence]
  {a b : ι → ℝ}

theorem Filled.solution [Finite ι] {u : S → ℝ} (hf : Filled P a u) (hp : Legal P) :
    Solution P a u where
  lip := hf.lip hp
  eq := hf.eq
  harmonic c := by
    have h := (real_wHolo_iff.mp (hf.weakHarmonic c)).2
    rwa [(c.isOpen_inter_preimage hp.isOpen_ocean).interior_eq] at h

namespace Reed
section
variable [Fintype ι] [ScalarEnergyLaws] [Scalar] (hp : Legal P)
include hp

private theorem pairing {u v : S → ℝ} (hu : Filled P a u) (hv : Filled P b v) :
    b ⬝ᵥ influx P a = -(total (u + v) - total u - total v) := by
  obtain ⟨s,hs,h⟩ := hp.buffer
  rw [ScalarEnergyLaws.pairing hp (hu.solution hp) (Scalar.light (hv.lip hp)) hv.eq hs h,
      neg_neg, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by rw [rim_influx hp hu (h.width hs i)]

private theorem reciprocity (a b : ι → ℝ) :
    a ⬝ᵥ influx P b = b ⬝ᵥ influx P a := by
  rw [pairing hp (hp.filled b) (hp.filled a), pairing hp (hp.filled a) (hp.filled b), add_comm]
  ring

omit [ScalarEnergyLaws] [Scalar] in
private theorem const (x : ℝ) : influx P (fun _ => x) = 0 := by
  funext i
  simpa using (real_flux hp (filled_const x) i (x + 1)).symm

private theorem quadratic :
    (fun a => -(a ⬝ᵥ influx P a) / 2) = fee P := by
  refine Rate.eq_fee ⟨fun x => by rw [const hp]; simp, ?_⟩ fun a => ⟨_,hp.filled a⟩
  intro a b u hu
  let F (t : ℝ) := -(a ⬝ᵥ influx P a + t * ((b-a) ⬝ᵥ influx P a) +
    t * ((b-a) ⬝ᵥ influx P a + t * ((b-a) ⬝ᵥ influx P (b-a)))) / 2
  have hd : HasDerivAt F (-((b-a) ⬝ᵥ influx P a)) 0 := by
    refine HasDerivAt.congr_deriv ((((hasDerivAt_const ..).add ((hasDerivAt_id' _).mul_const _)).add
      ((hasDerivAt_id' _).mul ((hasDerivAt_const ..).add
       ((hasDerivAt_id' _).mul_const _)))).neg.div_const (2:ℝ)) ?_
    ring
  simp_rw [real_flux hp hu, tsum_fintype]
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
    with t ht ht'
  have e : (fun i => chord (a i) (b i) (step t)) = a + t • (b-a) := by
    ext i
    rw [real_chord, step, Set.projIcc_of_mem _ ⟨ht, ht'⟩]
    simp; ring
  rw [e, add_dotProduct, smul_dotProduct, reciprocity hp a,
    reciprocity hp (b-a), add_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, reciprocity hp a (b-a)]
  rfl

private theorem wheel : FluxLaws P where
  flux_eq hf := real_flux hp hf
  add a b := dotProduct_eq_iff.mp fun c => by
    rw [dotProduct_comm _ c, dotProduct_comm _ c, dotProduct_add,
        reciprocity hp c, reciprocity hp c, reciprocity hp c, add_dotProduct]
  smul r a := dotProduct_eq_iff.mp fun c => by
    rw [dotProduct_comm _ c, dotProduct_comm _ c, dotProduct_smul,
        reciprocity hp c, reciprocity hp c, smul_dotProduct]
  balance a := by
    have h := reciprocity hp (fun _ => 1) a
    rw [const hp, dotProduct_zero] at h
    simpa [dotProduct, tsum_fintype] using h
  reciprocity a b := by simpa [tsum_fintype,dotProduct] using reciprocity hp a b
  value a := by rw [← quadratic hp, tsum_fintype]; rfl
  bound hf _ _ hw _ hm := by
    rename_i a f i w M
    have k := hf.flux_bound hp hw hm (a i + 1)
    simpa [real_flux hp hf,Real.dist_eq] using k

private theorem honey {u : S → ℝ} (h : Filled P a u) : fee P a = total u := by
  rw [← quadratic hp]
  beta_reduce
  rw [pairing hp h h, ScalarEnergyLaws.double (Scalar.light (h.lip hp))]
  ring

end
end Reed

variable [ScalarEnergyLaws] [Scalar]

theorem Legal.wheel [Finite ι] (hp : Legal P) : FluxLaws P := by
  let := Fintype.ofFinite ι
  exact Reed.wheel hp

theorem ScalarFillingEnergy.of_prerequisites : ScalarFillingEnergy where
  total hp _ _ h := by
    rename_i S _ _ _ _ ι _ P a u
    let := Fintype.ofFinite ι
    exact ⟨h.solution hp, Reed.honey hp h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
