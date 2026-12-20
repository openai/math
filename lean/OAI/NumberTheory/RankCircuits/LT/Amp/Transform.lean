module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Function

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {φ ψ f : X → ℂ} {A B : Amp X}

lemma Density.change_measure (h : A.Density μ φ) {ν : Measure X} {c : ENNReal}
    (e : μ = c • ν) : A.Density ν (fun x => (c.toReal : ℂ) * φ x) := by
  refine ⟨continuous_const.mul h.cont,h.compact.mul_left,?_⟩
  intro f hf
  rw [h.eval hf,e,integral_smul_measure,Complex.real_smul, ← integral_const_mul]
  simp only [mul_assoc]

lemma Density.unrestrict {s : Set X} (h : A.Density (μ.restrict s) φ)
    (z : ∀ x ∉ s, φ x = 0) : A.Density μ φ := by
  refine ⟨h.cont,h.compact,?_⟩
  intro f hf
  rw [h.eval hf]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [z x hx,zero_mul])

variable [BorelSpace X] [BorelSpace Y]
variable {ψ : Y → ℂ}

lemma Density.push_map (h : A.Density μ φ)
    {p : X → Y} (hp : Continuous p)
    (c : Continuous ψ) (k : HasCompactSupport ψ)
    (e : ∀ x, ψ (p x) = φ x) :
    (A.push p).Density (μ.map p) ψ := by
  refine ⟨c,k,?_⟩
  intro f hf
  rw [push_apply _ hp hf,h.eval (by fun_prop),integral_map hp.measurable.aemeasurable
    (by exact (c.mul hf).aestronglyMeasurable)]
  simp only [e]

lemma Density.push_homeo (h : A.Density μ φ) (e : X ≃ₜ Y) :
    (A.push e).Density (μ.map e) (fun y => φ (e.symm y)) :=
  h.push_map e.continuous (h.cont.comp e.symm.continuous)
    (h.compact.comp_homeomorph e.symm) (fun x => by rw [e.symm_apply_apply])

variable [T2Space X] [T2Space Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]

lemma Density.prod {B : Amp Y} (h : A.Density μ φ) (h' : B.Density ν ψ) :
    (A.prod B).Density (μ.prod ν) (fun z => φ z.1 * ψ z.2) := by
  have c : Continuous (fun z : X × Y => φ z.1 * ψ z.2) :=
    (h.cont.comp continuous_fst).mul (h'.cont.comp continuous_snd)
  have k : HasCompactSupport (fun z : X × Y => φ z.1 * ψ z.2) := by
    apply HasCompactSupport.of_support_subset_isCompact (h.compact.prod h'.compact)
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have d := density_ofDensity (μ.prod ν) c k
  suffices A.prod B = ofDensity (μ.prod ν) (fun z => φ z.1 * ψ z.2) by rw [this]; exact d
  apply ext_prod; intro f g hf hg
  rw [prod_apply_mul _ _ hf hg,d.eval (by fun_prop),h.eval hf,h'.eval hg,
    ← integral_prod_mul]
  congr 1; funext z; exact mul_mul_mul_comm ..

end OAI.NumberTheory.RankCircuits.LT.Amp
