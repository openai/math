module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Charge
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.ChargeOrbit
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.SolutionsProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketRecover
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Window
import OAI.NumberTheory.Langlands.GlobalLanglandsGroupLevel
import OAI.NumberTheory.Langlands.QuotientSeparation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Charge consequence. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {n : ℕ} {D : Type*}

open _root_.Filter SatakeEq Module

local notation "H" => (Fin n → ZF K ι)

private def op (move : D → H → D) (g : H) : End ℂ (D → ℂ) where
  toFun := translate move g
  map_add' _ _ := funext fun _ ↦ mul_add ..
  map_smul' _ _ := funext fun _ ↦ mul_left_comm ..

variable {move : D → (Fin n → ZF K ι) → D} {y : D → ℂ}

private lemma one (h : ∀ x, y (move x 1) = y x) : op move 1 y = y := by
  change translate move 1 y = y
  funext x
  simp [translate,_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.reading,_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.weight,h]

private lemma mul (h : ∀ x g h, y (move (move x g) h) = y (move x (g * h)))
    (g f : H) :
    op move g (op move f y) = op move (g*f) y := by
  change translate move g (translate move f y) = translate move (g*f) y
  funext x
  simp [translate,_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.reading,_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.weight,h, ← mul_assoc,
    Finset.sum_add_distrib,mul_add,Real.exp_add]

variable [Stabilizers K] [PrimeDistribution K]

private lemma spans {X : FRep ℂ (ZF K ι)} (hx : X.Simple) (hc : X.IsContinuous) :
    ∀ᶠ q in atTop, ∀ S : Set (ZF K ι),
      (∀ᶠ v in degreeOne F, ∀ f₀ ∈ frobs K ι v, ∃ f ∈ S,
        levelMap K ι q f = levelMap K ι q f₀) →
      Submodule.span ℂ (X.ρ '' S) = ⊤ := by
  have : SmallKernels K := ⟨LieQuotient.exists_kernel_subset⟩
  filter_upwards [levels_frep hc] with q hq S h
  refine top_unique (hx.span_range.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨g,rfl⟩
  let p : (Unit → End ℂ X) →ₗ[ℂ] End ℂ X := LinearMap.proj ()
  change (fun _ : Unit ↦ X.ρ g) ∈ (Submodule.span ℂ (X.ρ '' S)).comap p
  refine (Submodule.span_le.mpr ?_) (tuple_mem_frob_span (fun _ ↦ X) (fun _ ↦ hc) h g)
  rintro _ ⟨f₀,⟨v,hv,hf₀⟩,rfl⟩
  obtain ⟨f,hf,e⟩ := hv f₀ hf₀
  have ez : levelMap K ι q (f₀⁻¹ * f) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  have e1 : X.ρ (f₀⁻¹ * f) = 1 := hq ez
  change X.ρ f₀ ∈ Submodule.span ℂ (X.ρ '' S)
  refine Submodule.subset_span ⟨f,hf,?_⟩
  rw [← mul_inv_cancel_left f₀ f,map_mul,e1,mul_one]

variable [HasCoeff K] [HasPicard K] [NeZero n] {π : UCusp F n}

theorem MainAt.charge (hm : MainAt K ι π) (hc : π.Centered)
    (hne : y ≠ 0)
    (h1 : ∀ x, y (move x 1) = y x)
    (ht : ∀ x g h, y (move (move x g) h) = y (move x (g * h)))
    (hi : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Interpolates (motionPlacements K ι) π.satake (fun x g ↦ translate move g y x)) :
    ChargeAt K ι π move y := by
  let X := (xRep K ι π).rep
  let B := X.boxPower n
  have hx := hm.toMatch hc
  have hs := hm.solutions hc
  let R := Submodule.span ℂ (Set.range fun x g ↦ translate move g y x)
  have orbit (w : ⋀[ℂ]^n X) (hw : w ≠ 0) :
      ∃ L : B →ₗ[ℂ] (D → ℂ), Function.Injective L ∧ L (epsilon X w) = y ∧
        (∀ g v, L (B.ρ g v) = translate move g (L v)) ∧
        R = LinearMap.range (detMap X w) := by
    refine charge_orbit hx.simple_box _ (hx.spans hw) (op move) y hne (one h1) (mul ht)
      (detMap X w) (fun _ _ ↦ rfl) ?_
    obtain ⟨p,hp,-,e⟩ := hi
    intro x
    refine mem_of_finite (Submodule.closed_of_finiteDimensional _) _ (fun t ↦ ?_)
    obtain ⟨f,hf,id,eq⟩ := e x t t.finite_toSet
    refine ⟨f,(hs.image w hw f).mpr ⟨hf,hp.mono fun _ h ↦ h.mono fun v hv z hz ↦ ?_⟩,
      fun _ h ↦ eq h⟩
    obtain ⟨z',h',hz'⟩ := hv z hz
    exact ⟨z',h',fun a _ ↦ id v z' hz' a (Set.mem_univ _)⟩
  have iso (w : ⋀[ℂ]^n X) (hw : w ≠ 0) :
      ∃ e : B ≃ₗ[ℂ] (chargeSpan move y),
        (e (epsilon X w) : D → ℂ) = y ∧
        ∀ g v, (e (B.ρ g v) : D → ℂ) = translate move g (e v) := by
    obtain ⟨L,il,Lw,comm,-⟩ := orbit w hw
    have eq : chargeSpan move y = LinearMap.range L := by
      have im : (fun g ↦ translate move g y) = L ∘ (fun g ↦ B.ρ g (epsilon X w)) :=
        funext fun g ↦ by simp only [Function.comp_apply,comm,Lw]
      have hs : Submodule.span ℂ (Set.range fun g ↦ B.ρ g (epsilon X w)) = ⊤ := hx.spans hw
      rw [chargeSpan,im, Set.range_comp, ← Submodule.map_span, hs, Submodule.map_top]
    rw [eq]
    exact ⟨LinearEquiv.ofInjective L il,Lw,comm⟩
  obtain ⟨w,hw⟩ := hs.hasVolume
  obtain ⟨e,-,-⟩ := iso w hw
  obtain ⟨L,-,Lw,comm,hR⟩ := orbit w hw
  refine ⟨iso, ?_, ?_, ?_⟩
  · have d : X.dim = n := hx.dim
    rw [← e.finrank_eq]
    change (X.boxPower n).dim = _
    simp [FRep.boxPower,FRep.dim_piBox,d]
  · intro m
    change m ∈ R ↔ _
    rw [hR]
    exact hs.image w hw m
  · filter_upwards [spans hx.simple hx.continuous] with q hq S hS
    let u := fun g ↦ B.ρ g (epsilon X w)
    have im : (fun g ↦ translate move g y) = L ∘ u :=
      funext fun g ↦ by simp only [u, Function.comp_apply,comm,Lw]
    have hs₁ : Submodule.span ℂ (Set.range u) = ⊤ := hx.spans hw
    have hs₂ : Submodule.span ℂ (u '' {g | ∀ i, g i ∈ S}) = ⊤ :=
      hx.spans_on hw (hq S hS)
    rw [chargeSpan,im, Set.image_comp, Set.range_comp, ← Submodule.map_span,
      ← Submodule.map_span, hs₁, hs₂]

theorem Result.charge (h : Result K) : Charge K := by
  intro F _ _ ι n hn π hc D move y
  have : NeZero n := ⟨by omega⟩
  exact (h.main ι π).charge hc

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
