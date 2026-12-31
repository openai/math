module

public import OAI.NumberTheory.Langlands.HTFrame.FrameBasic
public import OAI.NumberTheory.Langlands.InertiaAPI
public import OAI.ArithmeticGeometry.Langlands.Sen.InertiaAPI
import OAI.NumberTheory.Langlands.FRep.IsContinuous.Rational
import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Sen's criterion and trivial labelled weights
-/


set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame

open ArithmeticGeometry.Langlands


open Filter Topology Module FRep AbsGal
variable [Sen.InertiaAPI] {p : ℕ} [Fact p.Prime]

lemma criterion {G : Type} [Group G] [TopologicalSpace G]
    (f : G →ₜ* Gp p) (hf : IsOpenEmbedding f)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℚ_[p])
    (M : Matrix ι ι (Cp p)) (hu : IsUnit M)
    (hM : ∀ᶠ g in 𝓝 1, (ρ g).map (algebraMap _ _) * (f g • M) = M) :
    ∀ᶠ g in 𝓝 1, f g ∈ inertia ℚ_[p] → ρ g = 1 := by
  have hh := hf.isOpenMap.image_mem_nhds hM
  rw [map_one] at hh
  obtain ⟨E, he, he'⟩ := (krullTopology_mem_nhds_one_iff ..).mp hh
  let H : Subgroup (Gp p) := E.fixingSubgroup
  have ho : IsOpen (H : Set (Gp p)) := E.fixingSubgroup_isOpen
  choose k hk hk' using (fun g : H => he' g.property)
  let j : H →* G := {
    toFun := k
    map_one' := hf.injective (by rw [hk', map_one]; rfl)
    map_mul' := fun _ _ => hf.injective (by rw [map_mul, hk', hk', hk']; rfl)
  }
  have h := (Sen.InertiaAPI.criterion ho (ρ.comp j) hu fun g => by
    change (ρ (k g)).map _ * (g.val • M) = M
    rw [← hk' g]
    exact hk g).2.2
  have him := ho.isOpenMap_subtype_val.image_mem_nhds h
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by simpa using f.continuous.tendsto 1
  filter_upwards [ht him] with g hg
  obtain ⟨u, hu, he⟩ := hg
  have hej : j u = g := hf.injective ((hk' u).trans he)
  rw [← he, ← hej]
  exact hu

variable [PeriodRings] [GeoFrameAPI]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma rational (Y : FRep ℚ_[p] (AbsGal K)) (h : (Y.baseChange (QpBar p)).LocalGeometric)
    (τ : PEmbedding p K)
    (h0 : ∀ n, n ∈ (Y.baseChange (QpBar p)).localHT τ → n = 0) :
    ∀ᶠ g in 𝓝 1, g ∈ inertia K → g ∈ (Y.baseChange (QpBar p)).ρ.ker := by
  refine withChoice τ fun c hc σ he => ?_
  let b := finBasis ℚ_[p] Y
  obtain ⟨⟨w, M, hm⟩, hw⟩ := h.htFrame c hc τ σ he (Algebra.TensorProduct.basis _ b)
  have hw0 (i) : w i = 0 := h0 _ (by rw [hw w M hm]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hc' := c.isOpenEmbedding_galMap (c.finite_of_padic hc)
  have hM : ∀ᶠ g in 𝓝 1, ((Y.toMatrix b) g).map (algebraMap _ _) * (c.galMap g • M) = M := by
    filter_upwards [hm.2] with g hg
    have heq :
        (((Y.baseChange (QpBar p)).toMatrix (Algebra.TensorProduct.basis _ b)) g).map (coeff σ) =
        (Y.toMatrix b g).map (algebraMap _ _) := by
      rw [toMatrix_baseChange]
      ext
      change algebraMap _ _ (σ (algebraMap _ _ _)) = _
      rw [σ.commutes, ← IsScalarTower.algebraMap_apply]
      rfl
    rw [heq] at hg
    simpa only [diagonal, hw0, zpow_zero, Matrix.diagonal_one, mul_one] using hg
  filter_upwards [criterion c.galMap hc' (Y.toMatrix b) M hm.1 hM] with g hg
  intro hi
  specialize hg ((c.galMap_mem_inertia hc.continuous g).mpr hi)
  rw [ker_baseChange, MonoidHom.mem_ker]
  apply (LinearMap.toMatrix b b).injective
  exact hg.trans (LinearMap.toMatrix_id _).symm

public lemma inertiaAPI [GeoAPI] : GeoInertiaAPI where
  finite_inertia {K} _ _ _ {p} _ {X} h hp h0 := by
    obtain ⟨Y, _, ι, _, σ, ⟨i, hi⟩, e⟩ := h.isContinuous.exists_rational ℚ_[p]
    let := Fintype.ofFinite ι
    obtain ⟨τ⟩ := PEmbedding.nonempty_iff.mpr hp
    have hyg := e.localGeometric_iff.mpr (localGeometric_pi_iff.mpr fun j => h.map (σ j))
    have hy0 : ∀ n, n ∈ (Y.baseChange (QpBar p)).localHT τ → n = 0 := by
      rw [e.localHT, localHT_pi (fun j => h.map (σ j))]
      intro n hn
      obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hn
      let υ := τ.map (σ j)⁻¹
      have he : τ = υ.map (σ j) := by
        ext x
        change _ = (σ j) ((σ j).symm _)
        rw [AlgEquiv.apply_symm_apply]
      rw [he, h.localHT_map] at hj
      exact h0 _ _ hj
    have hker := (e.tensorGenerated.of_surjective _ (proj_surjective _ i)).ker_le
    rw [ker_map] at hker
    have ho : (X.comp (inertia K).subtype).OpenKer := by
      rw [openKer_iff_eventually]
      filter_upwards [(continuous_subtype_val.tendsto (1 : inertia K)).eventually
        (rational Y hyg τ hy0)] with g hg
      exact hker (hg g.property)
    exact (ho.finite_image isCompact_univ).subset
      (by rintro _ ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, Set.mem_univ _, rfl⟩)

end OAI.NumberTheory.Langlands.HTFrame
