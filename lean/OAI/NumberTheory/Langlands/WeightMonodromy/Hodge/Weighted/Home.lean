module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.HouseBridge
import OAI.LinearAlgebra.Langlands.MaxBasis
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Score
import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.ArithmeticGeometry.Langlands.GeoRatAPI.RatAPI
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.NumberTheory.Langlands.RatClosure

/-!
# House bridge

Choose crate. Passage to block representation is restriction
of coefficients; de Rhamness and positivity in that representation
suffice, testing at our chosen place above p.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

namespace Core

open Analysis.Langlands LinearAlgebra.Langlands

open Module

variable {p : ℕ} [Fact p.Prime]

private theorem exists_crate (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] :
    Nonempty (Crate p K) := by
  have := LocalFld.finiteDimensional ℚ_[p] K
  let v : integers K → K := Subtype.val
  have span : Submodule.span ℚ_[p] (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Metric.closedBall_mem_nhds (0 : K) zero_lt_one) ?_)⟩
    intro x hx
    have h : ‖x‖ ≤ 1 := by simpa using hx
    exact Submodule.subset_span ⟨⟨x, h⟩, rfl⟩
  obtain ⟨b, s, hb, good⟩ := exists_basis_coord_norm_le_one
    (finBasis ℚ_[p] K) v span (fun l => l.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have : NeZero (finrank ℚ_[p] K) := ⟨finrank_pos.ne'⟩
  refine ⟨⟨_, b, fun x => ⟨fun h => good ⟨x, h⟩, fun h => ?_⟩⟩⟩
  rw [← b.sum_repr x]
  apply (integers K).sum_mem
  intro i _
  change ‖_ • b i‖ ≤ _
  rw [norm_smul, ← hb i]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (s i).property

variable (c : Core p)

private theorem continuous_house : c.rep.IsContinuous := by
  suffices h : c.R.rep.IsContinuous from h.map _ c.iso.continuous
  apply FRep.isContinuous_of_basis (Pi.basisFun _ _)
  intro i f
  change (c.R.ι → c.K) →ₗ[c.K] c.K at f
  change Continuous (fun g => f (c.R.act g _))
  simp_rw [c.R.act_basisFun]
  exact f.continuous_of_finiteDimensional.comp
    (c.R.continuous_row.comp (continuous_id.mul continuous_const))

private def alg [NormedAlgebra ℚ_[p] c.K] : c.K →ₐ[ℚ_[p]] QpBar p where
  __ := c.j
  commutes' x := RingHom.congr_fun (ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p)
    (c.j.comp _) _
    (c.iso.continuous.comp (isometry_algebraMap _ _).continuous)
    (isometry_algebraMap _ _).continuous) x

variable [PeriodRings]

local notation "G" => AbsGal ℚ_[p]
local notation "ι" => MonoidHom.id G

private theorem change_field {E : Type} [Field E] [Algebra ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] [Algebra E (QpBar p)] [IsScalarTower ℚ_[p] E (QpBar p)]
    (X : FRep E G) {Y : FRep ℚ_[p] G}
    (e : (X.restrictScalars ℚ_[p]).Iso Y)
    (h : Y.DRAdmissible ι) :
    (X.baseChange (QpBar p)).DRAdmissible ι ∧
      (Y.DdRFil ι 1 = ⊥ → (X.baseChange (QpBar p)).DdRFil ι 1 = ⊥) := by
  constructor
  · exact (X.admissible_baseChange_iff _ _).mpr
      ((X.admissible_restrict_iff ℚ_[p] _).mp (e.admissible_iff.mpr h))
  · intro hh
    have := Submodule.subsingleton_iff_eq_bot.mpr (e.vanishes_fil.mpr hh)
    have : Subsingleton (X.DdRFil ι 1) := (X.restrictDdRFil ℚ_[p] ι 1).surjective.subsingleton
    exact Submodule.subsingleton_iff_eq_bot.mp
      (X.baseChangeDdRFil _ ι 1).surjective.subsingleton

private theorem back [NormedAlgebra ℚ_[p] c.K]
    (C : Crate p c.K) (h : (c.house C).localRep.DRAdmissible ι) :
    (c.rep.galRes (localPlace p)).DRAdmissible ι ∧
      ((c.house C).localRep.DdRFil ι 1 = ⊥ →
        (c.rep.galRes (localPlace p)).DdRFil ι 1 = ⊥) := by
  let := c.j.toAlgebra
  have : IsScalarTower ℚ_[p] c.K (QpBar p) :=
    IsScalarTower.of_algebraMap_eq (fun x => (c.alg.commutes x).symm)
  have := LocalFld.finiteDimensional ℚ_[p] c.K
  refine change_field (c.R.rep.galRes (localPlace p)) ?_ h
  exact ⟨{
    toLinearEquiv := (ResScalar.equiv ℚ_[p] c.K (c.R.ι → c.K)).trans (c.inside C)
    isIntertwining' g := LinearMap.ext (fun x => c.inside_act C _ _)
  }⟩

end Core

theorem home [PeriodRings] [GeoRatAPI] : HouseBridge := by
  intro p _ c hf
  have hn := norm_resChar c.K
  rw [c.resChar_eq] at hn
  let := padicAlgebra p c.K hn
  obtain ⟨C⟩ := Core.exists_crate (p := p) c.K
  refine ⟨_, C, fun h => ?_⟩
  obtain ⟨had, hbot⟩ := c.back C h
  have hg := (GeoRatAPI.geometric_iff (localPlace p) c.rep).mpr ⟨c.continuous_house, hf, had⟩
  exact ⟨hg, fun h => (GeoRatAPI.effective_iff (localPlace p) hg).mpr (hbot h)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
