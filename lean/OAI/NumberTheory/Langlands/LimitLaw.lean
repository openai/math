module

public import OAI.NumberTheory.Langlands.MeterLimit
public import OAI.NumberTheory.Langlands.Meter.Law

/-!
# Convergence of normalized laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [Lattice M] [BoundedOrder M] [Ranked M]
  {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S]

namespace Meter

omit [TopologicalSpace S] [BorelSpace S]

variable (m : Meter M S)

/-- Finite-measure bundle for `law`, the normalized law. -/
def finiteLaw : FiniteMeasure S := ⟨m.law, inferInstance⟩

theorem mass_eq :
    m.finiteMeasure.mass = (rk (⊤ : M) - rk (⊥ : M)).toNNReal := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  exact m.measure_univ

theorem mass_pos [Nontrivial M] : 0 < m.finiteMeasure.mass := by
  rw [mass_eq, Real.toNNReal_pos, sub_pos]
  exact rk_strictMono bot_lt_top

theorem mass_smul_law : m.finiteMeasure.mass • m.finiteLaw = m.finiteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_smul, ENNReal.smul_def, FiniteMeasure.ennreal_mass]
  exact m.smul_law

theorem mass_smul_law' (c : ℝ≥0) :
    (c • m.finiteMeasure).mass • m.finiteLaw = c • m.finiteMeasure := by
  have e : (c • m.finiteMeasure).mass = c * m.finiteMeasure.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_smul,
      Measure.smul_apply, ENNReal.coe_mul, FiniteMeasure.ennreal_mass]
    rfl
  rw [e, mul_smul, mass_smul_law]

end Meter

namespace RankLimit

variable {p : RankLimit U L c M} {w : ∀ i, Meter (L i) S}
    [Nontrivial M]

theorem IsMeterLimit.tendsto_law {m : Meter M S} (h : p.IsMeterLimit w m) :
    Tendsto (fun i ↦ (w i).finiteLaw) U.f (𝓝 m.finiteLaw) := by
  have hm := p.tendsto_mass w
  rw [← m.mass_eq] at hm
  have he := (hm.inv₀ m.mass_pos.ne').smul h.tendsto
  have hi : m.finiteMeasure.mass⁻¹ • m.finiteMeasure = m.finiteLaw :=
    (inv_smul_eq_iff₀ m.mass_pos.ne').mpr m.mass_smul_law.symm
  rw [hi] at he
  exact he.congr' ((hm.eventually (lt_mem_nhds m.mass_pos)).mono fun i hi ↦
    (inv_smul_eq_iff₀ (ne_of_gt hi)).mpr ((w i).mass_smul_law' _).symm)

variable (p)

theorem exists_meterLimit_of_tendsto_law [RankCC M] [PseudoMetrizableSpace S]
    {μ : FiniteMeasure S}
    (h : Tendsto (fun i ↦ (w i).finiteLaw) U.f (𝓝 μ)) :
    ∃ m, p.IsMeterLimit w m ∧ m.finiteLaw = μ := by
  have h' := (p.tendsto_mass w).smul h
  simp only [Meter.mass_smul_law'] at h'
  obtain ⟨m,hm,_⟩ := p.exists_meterLimit_of_tendsto w h'
  exact ⟨m,hm,tendsto_nhds_unique hm.tendsto_law h⟩

end RankLimit

end OAI.NumberTheory.Langlands
