module

public import OAI.NumberTheory.Langlands.ParamBasic

import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.InsertionTrace

/-! Trace construction of a preliminary parameter. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Module

variable {G : Type*} [Group G] [TopologicalSpace G] {ι : Type} [Fintype ι]
  {Y : ι → FRep ℂ G}

private theorem aux {J W : Type} [Fintype J] [AddCommGroup W] [Module ℂ W]
    (X : J → FRep ℂ G) (hc : ∀ j, (X j).IsContinuous)
    (span : Submodule.span ℂ (Set.range fun g j ↦ (X j).ρ g) = ⊤)
    (L : ι → (∀ j, End ℂ (X j)) →ₐ[ℂ] End ℂ W)
    (cm : Pairwise fun i i' ↦ ∀ a b, Commute (L i a) (L i' b))
    (w : W) (hw : w ≠ 0) (u : G → W)
    (hu : ∀ g, (∑ i, L i (fun j ↦ (X j).ρ g)) w = u g)
    (h : ∀ g, u g ∈ Submodule.span ℂ {w}) :
    ∃ P : Param G, ∀ g, u g = P.char g • w := by
  let A := ∀ j, End ℂ (X j)
  let R g j := (X j).ρ g
  let D := (LinearMap.applyₗ w).comp (∑ i, (L i).toLinearMap)
  have Da (a : A) : D a = (∑ i, L i a) w := by
    change ((∑ i, (L i).toLinearMap) a) w = _
    rw [LinearMap.sum_apply]; rfl
  have DR g : D (R g) = u g := (Da _).trans (hu g)
  have mem : (⊤ : Submodule ℂ A) ≤ (Submodule.span ℂ {w}).comap D := by
    rw [← span, Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    change D (R g) ∈ Submodule.span ℂ {w}
    rw [DR]
    exact h g
  obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℂ hw
  let t := ℓ.comp D
  have Dt a : D a = t a • w := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (show D a ∈ Submodule.span ℂ {w} from mem trivial)
    change _ = ℓ (D a) • w
    rw [← hc, map_smul, hℓ, smul_eq_mul, mul_one]
  obtain ⟨n,hn⟩ := insertion_trace L cm w hw t
    (fun a ↦ (Da a).symm.trans (Dt a))
  let P j : Param G := ⟨(X j).char, X j, hc _, rfl⟩
  refine ⟨∑ j, n j • P j, fun g ↦ ?_⟩
  rw [← DR, Dt, hn, Param.char_sum, Finset.sum_apply]
  simp_rw [Param.char_nsmul, Pi.smul_apply, nsmul_eq_mul]
  rfl

/-- A common eigenline of Lie insertions determines a Parameter via
the eigenvalue character. -/
theorem param_insertion (hs : ∀ i, (Y i).Simple) (hc : ∀ i, (Y i).IsContinuous)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (ins : ∀ i, End ℂ (Y i) →ₐ[ℂ] End ℂ W)
    (cm : Pairwise fun i j ↦ ∀ a b, Commute (ins i a) (ins j b))
    (w : W) (hw : w ≠ 0)
    (h : ∀ g, (∑ i, ins i ((Y i).ρ g)) w ∈ Submodule.span ℂ {w}) :
    ∃ P : Param G, ∀ g, (∑ i, ins i ((Y i).ρ g)) w = P.char g • w := by
  let setoid : Setoid ι := ⟨fun i j ↦ (Y i).Iso (Y j), fun i ↦ FRep.Iso.refl _,
    FRep.Iso.symm, FRep.Iso.trans⟩
  let J := Quotient setoid
  let := Fintype.ofFinite J
  let q := Quotient.mk setoid
  let X (j : J) := Y (Quotient.out j)
  let e i : (X (q i)).Equiv (Y i) := Classical.choice
    (show (X (q i)).Iso (Y i) from Quotient.mk_out (s := setoid) i)
  let R (g : G) j := (X j).ρ g
  have span : Submodule.span ℂ (Set.range R) = ⊤ := by
    refine FRep.span_range_simple X (fun j ↦ hs _) (fun j k ne he ↦ ne ?_)
    rw [← Quotient.out_eq j, ← Quotient.out_eq k]
    exact Quotient.sound he
  let A := ∀ j, End ℂ (X j)
  let pr i : A →ₐ[ℂ] End ℂ (Y i) :=
    ((e i).toLinearEquiv.conjAlgEquiv ℂ).toAlgHom.comp (Pi.evalAlgHom _ _ (q i))
  let L i := (ins i).comp (pr i)
  refine aux X (fun j ↦ hc _) span L
    (fun i j ne a b ↦ cm ne (pr i a) (pr j b)) w hw _ (fun g ↦ ?_) h
  have eq i : L i (R g) = ins i ((Y i).ρ g) := by
    change ins i (pr i (R g)) = _
    congr 1
    ext x
    change e i ((X (q i)).ρ g ((e i).toLinearEquiv.symm x)) = _
    rw [(e i).comm]
    exact congrArg _ ((e i).toLinearEquiv.apply_symm_apply _)
  change (∑ i, L i (R g)) w = _
  simp_rw [eq]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
