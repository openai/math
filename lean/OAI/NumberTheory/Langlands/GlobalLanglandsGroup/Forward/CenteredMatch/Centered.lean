module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Axis
public import OAI.NumberTheory.Langlands.SatakeEq.Motion
public import OAI.NumberTheory.Langlands.SatakeEq.DetMap
public import OAI.NumberTheory.Langlands.RootsBase

import OAI.NumberTheory.Langlands.SatakeEq.Insertion
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.PiBoxBasic
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Centered parameter setup; easy direction of solution theorem. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open _root_.Filter SatakeEq Module

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] {n : ℕ} {S : FinPlace F → Multiset ℂ}
  {X : FRep ℂ (ZF K ι)}

structure CenteredMatch (n : ℕ) (S : FinPlace F → Multiset ℂ)
    (X : FRep ℂ (ZF K ι)) : Prop where
  simple : X.Simple
  continuous : X.IsContinuous
  dim : X.dim = n
  centered (t) : X.ρ (t,1) = 1
  matches' : ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, X.roots f = S v

namespace CenteredMatch

open Extensions

variable (h : CenteredMatch n S X)
include h

theorem card : ∀ᶠ v in cofinite, (S v).card = n ∧ 0 ∉ S v := by
  filter_upwards [h.matches'] with v hv
  obtain ⟨f,hf⟩ := nonempty_frobs K ι v
  rw [← hv f hf,FRep.card_roots,h.dim]
  simp

theorem traces : ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, ∀ a : ℤ,
    (S v).zpowerSum a = X.char (f ^ a) := by
  filter_upwards [h.matches'] with v hv f hf a
  rw [← hv f hf,FRep.zpowerSum_roots]

theorem compact (z : ZF K ι) : X.ρ (1,z.2) = X.ρ z := by
  calc
    _ = X.ρ (z.1,1) * X.ρ (1,z.2) := by rw [h.centered,one_mul]
    _ = _ := by simp [← map_mul]

theorem simple_compact : (X.comp (MonoidHom.inr _ _)).Simple := by
  refine FRep.simple_of_span_range h.simple.dim_pos ?_
  refine top_unique (h.simple.span_range.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨z,rfl⟩
  exact ⟨z.2, h.compact z⟩

theorem compact_box (g : Fin n → ZF K ι) :
    (X.boxPower n).ρ (kIncl (kPart g)) = (X.boxPower n).ρ g := by
  simp only [FRep.boxPower,FRep.ρ_piBox]
  exact congrArg PiTensorProduct.map (funext fun i ↦ h.compact (g i))

theorem simple_box : (X.boxPower n).Simple :=
  FRep.simple_piBox fun _ ↦ h.simple

theorem hasVolume : ∃ w : ⋀[ℂ]^n X, w ≠ 0 := exists_wedge h.dim

variable {w : ⋀[ℂ]^n X}

/-- Even restricting to a spanning set in each variable, the determinant orbit spans. -/
theorem spans_on (hw : w ≠ 0) {T : Set (ZF K ι)}
    (ht : Submodule.span ℂ (X.ρ '' T) = ⊤) :
    Submodule.span ℂ ((fun g ↦ (X.boxPower n).ρ g (epsilon X w)) '' {g | ∀ i, g i ∈ T}) =
      ⊤ := by
  let eval : End ℂ (X.boxPower n) →ₗ[ℂ] X.boxPower n := LinearMap.applyₗ (epsilon X w)
  have he : Function.Surjective eval := by
    obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℂ (tensor_ne h.dim hw)
    exact fun v ↦ ⟨ℓ.smulRight v, by change ℓ _ • v = _; rw [hℓ,one_smul]⟩
  have all : Submodule.span ℂ ((X.boxPower n).ρ '' {g | ∀ i, g i ∈ T}) = ⊤ :=
    FRep.span_piBox _ (fun _ ↦ T) (fun _ ↦ ht)
  change Submodule.span ℂ ((eval ∘ (X.boxPower n).ρ) '' _) = _
  rw [Set.image_comp, ← Submodule.map_span, all, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr he

theorem spans (hw : w ≠ 0) :
    Submodule.span ℂ (Set.range (fun g ↦ (X.boxPower n).ρ g (epsilon X w))) = ⊤ := by
  simpa using h.spans_on hw (T := Set.univ) (by rw [Set.image_univ,h.simple.span_range])

theorem injective (hw : w ≠ 0) : Function.Injective (detMap X w) := by
  intro f f' e
  refine LinearMap.ext_on (h.spans hw) ?_
  rintro _ ⟨g,rfl⟩
  exact congr_fun e g

variable (w) (ℓ : Dual ℂ (X.boxPower n))

theorem continuous_detMap : Continuous (detMap X w ℓ) :=
  FRep.isContinuous_piBox (fun _ ↦ h.continuous) (epsilon X w) ℓ

theorem detMap_bounded : ∃ C, ∀ g, ‖detMap X w ℓ g‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_range ((h.continuous_detMap w ℓ).comp continuous_kIncl).norm).bddAbove
  exact ⟨C, fun g ↦ hC ⟨kPart g, by simp [detMap_apply,h.compact_box]⟩⟩

theorem detMap_time (g) (t : Times n) :
    detMap X w ℓ (g * tIncl t) = detMap X w ℓ g := by
  rw [detMap_apply, ← h.compact_box, map_mul, kPart_tIncl, mul_one,
    h.compact_box, detMap_apply]

theorem detMap_solution :
    IsSolution (motionPlacements K ι) (firstPowers n) S (detMap X w ℓ) := by
  refine ⟨h.continuous_detMap _ _, (hasLifts_motion ..).mpr (Eventually.of_forall fun _ ↦ ?_)⟩
  filter_upwards [h.traces] with v hv f hf
  refine ⟨f,rfl, fun a _ g ↦ ?_⟩
  rw [hv f hf]
  simp_rw [detMap_apply, map_mul, End.mul_apply]
  rw [← map_sum, ← map_sum]
  have ins : ∑ i : Fin n, (X.boxPower n).ρ (Pi.mulSingle i (f ^ a)) (epsilon X w) =
      X.char (f ^ a) • epsilon X w := by
    simp only [FRep.boxPower,FRep.ρ_piBox_mulSingle]
    exact insert_trace h.dim w (X.ρ (f ^ a))
  rw [ins,map_smul,map_smul,smul_eq_mul]

end CenteredMatch

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
