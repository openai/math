module

public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.AddCharacter.GlobalFourier
import OAI.NumberTheory.Langlands.HaarProduct
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.FourierUltra
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.RestrictedProduct.Power
import OAI.NumberTheory.Langlands.RestrictedProduct.Integral

/-!
# Integration and Fourier transform of vector tensors
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open _root_.MeasureTheory Adele

namespace Adele

variable {μ : ∀ v : Place K, Measure v.Comp} [∀ v, SigmaFinite (μ v)] {ν : Measure (Adele K)}
  {ι : Type*} [Fintype ι] {f : (v : Place K) → (ι → v.Comp) → ℂ}

theorem tensor_integral (h : RestrictedProduct.IsProductMeasure _ μ ν)
    (hm : ∀ᶠ v in cofinite, μ v (v.ring : Set _) = 1)
    (hst : ∀ᶠ v in cofinite, f v = {x | ∀ i, x i ∈ v.ring}.indicator 1)
    (hf : ∀ v, Integrable (f v) (Measure.pi fun _ => μ v)) :
    Integrable (tensor f) (Measure.pi fun _ => ν) ∧
      HasProd (fun v => ∫ x, f v x ∂(Measure.pi fun _ => μ v))
        (∫ x, tensor f x ∂(Measure.pi fun _ => ν)) := by
  let A (v : Place K) := {x : ι → v.Comp | ∀ i, x i ∈ v.ring}
  let e := RestrictedProduct.powerHomeo ι (Place.isOpen_ring (K := K))
  have ho : ∀ v, IsOpen (A v) := RestrictedProduct.isOpen_power ι Place.isOpen_ring
  have he : ∀ᶠ v in cofinite, ∀ x ∈ A v, f v x = 1 := by
    filter_upwards [hst] with v hv x hx
    rw [hv, Set.indicator_of_mem hx, Pi.one_apply]
  have hm' := RestrictedProduct.power_mass ι hm
  have hp : Multipliable (fun v => ∫ x, ‖f v x‖ ∂(Measure.pi fun _ => μ v)) := by
    apply multipliable_of_hasFiniteMulSupport
    change ∀ᶠ v in cofinite, _ = 1
    filter_upwards [hst, hm'] with v hv hm
    have ee (x) : ‖f v x‖ = (A v).indicator (fun _ => 1) x := by
      rw [hv, norm_indicator_eq_indicator_norm]
      simp [A]
    simp only [ee, integral_indicator (ho v).measurableSet, setIntegral_const, measureReal_def]
    change (Measure.pi fun _ => μ v) (A v) = 1 at hm
    rw [hm]
    simp
  have hint := (h.power ι Place.isOpen_ring hm).integral_tprod ho hm' hf he hp
  rw [e.measurableEmbedding.integrable_map_iff, e.measurableEmbedding.integral_map] at hint
  exact hint

end Adele

namespace IsPureSB

variable {ι : Type*} [Fintype ι] {f : (v : Place K) → (ι → v.Comp) → ℂ}
  {ψ : AddCharacter (Adele K)}

theorem integrable (hf : IsPureSB f) :
    Integrable (tensor f) (Measure.pi fun _ => haar K) :=
  (tensor_integral (isProductMeasure_haar K) (eventually_stdCharacter_haar K)
    hf.standard (fun v => (hf.isLocalSB v).integrable)).1

theorem fourier (hf : IsPureSB f) (hψ : ψ.IsGlobal) :
    IsPureSB (fun v => (ψ.loc v).fourierVec (f v)) := by
  refine ⟨fun v => AddCharacter.fourierVec_sb (hψ.loc_ne_one v) (hf.isLocalSB v), ?_⟩
  rw [Place.eventually_iff_finite]
  filter_upwards [Place.eventually_iff_finite.mp hf.standard,
    hψ.eventually_conductor_eq_zero] with v hv hc
  rw [hv]
  exact AddCharacter.fourierVec_integers (hψ.loc_ne_one v) hc

theorem fourierGlobalVec (hf : IsPureSB f) (hψ : ψ.IsGlobal) :
    ψ.fourierGlobalVec (tensor f) =
      tensor (fun v => (ψ.loc v).fourierVec (f v)) := by
  funext y
  let g v x := (ψ.loc v (x ⬝ᵥ vec v y) : ℂ) * f v x
  have hg : ∀ᶠ v in cofinite, g v = {x | ∀ i, x i ∈ v.ring}.indicator 1 := by
    filter_upwards [hf.standard, ψ.eventually_loc, eventually_vec y] with v hv hp hy
    funext x
    dsimp only [g]
    rw [hv]
    by_cases hx : x ∈ {x | ∀ i, x i ∈ v.ring}
    · rw [dotProduct, hp _ (v.ring.sum_mem fun i _ => v.ring.mul_mem (hx i) (hy i)),
        Circle.coe_one, one_mul]
    · rw [Set.indicator_of_notMem hx, mul_zero]
  have eq (x) : tensor g x = (ψ (x ⬝ᵥ y) : ℂ) * tensor f x := by
    have ed (v) : vec v x ⬝ᵥ vec v y = (x ⬝ᵥ y) v := by
      change _ = eval v _
      simp only [dotProduct, map_sum, map_mul]; rfl
    simp only [tensor, g, ed]
    exact (((ψ.hasProd_loc _).map Circle.coeHom (by fun_prop)).mul
      (hf.multipliable x).hasProd).tprod_eq
  have hi := (tensor_integral hψ.isProductMeasure hψ.eventually_haar_ring hg (fun v =>
    (ψ.loc v).integrable_fourierVecWith (hf.isLocalSB v).integrable _)).2.tprod_eq
  simp only [eq] at hi
  exact hi.symm

theorem fourierGlobalVec_fourier (hf : IsPureSB f) (hψ : ψ.IsGlobal) :
    ψ.fourierGlobalVec (tensor (fun v => (ψ.loc v).fourierVec (f v))) =
      fun x => tensor f (-x) := by
  rw [(hf.fourier hψ).fourierGlobalVec hψ]
  funext x
  exact tprod_congr fun v => AddCharacter.fourierVec_twice
    (hψ.loc_ne_one v) (hf.isLocalSB v) _

end IsPureSB
end OAI.NumberTheory.Langlands
