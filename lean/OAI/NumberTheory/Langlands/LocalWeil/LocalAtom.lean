module

public import OAI.NumberTheory.Langlands.KernelDefs
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.LocalWeil.Measurable
public import OAI.NumberTheory.Langlands.Ram.Contact
import OAI.NumberTheory.Langlands.UpperRam.Weight
import OAI.NumberTheory.Langlands.Ram.Projection
import OAI.NumberTheory.Langlands.Ram.Integral
import OAI.NumberTheory.Langlands.LocalWeil.Topology
import OAI.NumberTheory.Langlands.SecondCountable

/-!
# Local Weil intensity in finite extensions
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalWeil

open MeasureTheory.Langlands

open _root_.MeasureTheory Set UpperRam WeilDegree
open scoped ENNReal

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L] [IsGalois K L]

private lemma total {σ : Gal(L/K)} (hs : σ ≠ 1) :
    weight σ (Ram.upper K L 0) + ∫⁻ r in Ioi 0, weight σ (Ram.upper K L r) =
      ENNReal.ofReal (Ram.contactR σ) := by
  have hw (r : ℝ) : ENNReal.ofReal (Ram.contactDensity σ r) =
      weight σ (Ram.upper K L r) := by
    rfl
  have hn (r : ℝ) : 0 ≤ Ram.contactDensity σ r := by
    unfold Ram.contactDensity
    split <;> positivity
  rw [← Ram.integral_contactDensity hs, ofReal_integral_eq_lintegral_ofReal
      (Ram.integrableOn_contactDensity hs) (Filter.Eventually.of_forall hn)]
  simp_rw [hw]
  rw [show Ioi (-1:ℝ) = Ioc (-1) 0 ∪ Ioi 0 from
      (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  congr 1
  have : (∫⁻ _ in Ioc (-1:ℝ) 0, weight σ (Ram.upper K L 0)) = weight σ (Ram.upper K L 0) := by
    rw [setLIntegral_const,Real.volume_Ioc]; simp
  exact this.symm.trans (setLIntegral_congr_fun measurableSet_Ioc (fun r hr => by
    rw [Ram.upper_of_nonpos K L hr.2, Ram.upper_of_nonpos K L le_rfl]))

lemma local_atom (f : L →ₐ[K] AlgClosure K)
    (res : AbsGal K →ₜ* Gal(L/K)) (h : ∀ g x, f (res g x) = g (f x))
    {σ : Gal(L/K)} (hs : σ ≠ 1) :
    (subHaar (inertia _) + wildMeasure _ : Measure (LocalWeil K))
        (res.comp (toGalois K) ⁻¹' {σ}) =
      ENNReal.ofReal (Ram.contactR σ) := by
  have := LocalFld.finiteDimensional K L
  rw [weight_formula _ (Ram.upper K L),total hs]
  intro r
  change (ram r).map (res.toMonoidHom.comp (toGalois K).toMonoidHom) = _
  rw [← Subgroup.map_map,map_ram,Ram.map_upper_of_emb f _ h]

end OAI.NumberTheory.Langlands.LocalWeil
