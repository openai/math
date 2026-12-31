module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.StrictInput.StrictAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.Reflect.ReflectAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.FiniteRS.API
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint.EndpointPoles
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint.Compatible.EndpointReadout
import OAI.NumberTheory.Langlands.LocalIndependence
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.UCusp.GlobalLoc
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Detection in the global setting

Finite-place part of pu:deduction and dictionary. Strictness follows by
the self-pair local pole argument; compare with probes obtained by
globalization; apply `EndpointReadout`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open _root_.NumberField
open Endpoint BZ Param

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K] [FullLocalLaws K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}
  [HasNonarchAdmissibility] [HasFlath] [AllClassification]
  {v : FinPlace F} {P : Prolong K ι v}

lemma dual_roots (hw : WeakCorrTo K ι N) (reflected : Reflect K ι N)
    {x y X Y} (hx : Match N P x X) (hy : Match N P y Y) (ht : y.Tempered) :
    (X * Y.dual).eulerRoots = FiniteRS.pairRoots x y.dual := by
  obtain ⟨hn, π⟩ := hx
  obtain ⟨hm, τ⟩ := hy
  have h := reflected hn hm π τ.dual v
  rw [UCusp.loc_dual, HilbDual.toIrr_dual, hw.dual hm, URep.Class.euler, fullEuler_roots_eq _ P,
    URep.Class.toParam_mul, URep.Class.toParam_dual, comp_mul, ← dual_comp] at h
  exact h (tempered_dual ht)

public theorem findDictStrict [FiniteRS.Theory]
    (hw : WeakCorrTo K ι N) (hf : Globalization F)
    (hp : StrictInput F N) (reflected : Reflect K ι N) :
    FindDict K ι N := by
  intro v P
  apply Compatible.dictionary
  refine {
    rank := by rintro _ _ ⟨hn, _⟩; exact hn
    unitary := by rintro _ _ ⟨_, π⟩; exact HilbDual.unitarizable_toIrr _
    geom := by rintro _ _ ⟨_, π⟩; exact (coeff _ _ _).unitary_toParam.comp _
    dim := by
      rintro _ _ ⟨hn, π⟩
      rw [dim_comp, URep.Class.dim_toParam, hw.dim hn, HilbDual.rank_toIrr]
    bound := by
      rintro _ _ ⟨hn, π⟩
      exact strict (HilbDual.unitarizable_toIrr _) (hp v hn π)
    probe := fun σ hr ↦ by
      have : NeZero σ.rank := ⟨σ.pos.ne'⟩
      obtain ⟨π, h, _⟩ := hf.single v σ
      rw [← h]
      exact ⟨_, .loc hr π⟩
    cmp := fun hx hy t ↦ by
      rw [dual_roots hw reflected hx hy (probe_tempered _), P.q_eq, ← v.resCard_comp,
        count_probe]
  }

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
