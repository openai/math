module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchFloor
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
import OAI.NumberTheory.Langlands.Param.ArchInd
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.Place.Map

/-! Gamma rules by localization Mackey. -/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open _root_.NumberField NumberField GlobalLanglandsGroup
open scoped ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

private lemma card (P : Param (ZF K e)) :
    (shifts P).card = Module.finrank ℚ F * P.dim := by
  simp [shifts, Param.locInf, InfinitePlace.absDegree_comp,
    ← Finset.sum_mul, InfinitePlace.sum_mult_eq]

private lemma ind [LocMackey K] (P : Param (ZF K e)) :
    shifts (P.ind (axis K e).map) = shifts P := by
  classical
  let a := axis K e
  let b : LocalMaps a.f.base := default
  let v : InfinitePlace ℚ := default
  rw [shifts, shifts, Fintype.sum_unique]
  change ((P.ind a.map).locFamily.infinite v).shifts = _
  rw [Param.locFamily_ind a b]
  simp only [ParamFamily.ind, Param.locFamily_infinite]
  rw [Param.shifts_sum]
  exact Finset.sum_bij (fun w _ => w.val) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ => Subtype.ext)
    (fun w _ => ⟨⟨w, Subsingleton.elim ..⟩, @Finset.mem_univ _ (_) _, rfl⟩)
    (fun _ _ => Param.shifts_ind_map ..)

theorem gammaLaws [LocMackey K] : GammaLaws K where
  rules _ := {
    local_add := fun _ => Param.shifts_add
    card := card
    re := by
      intro P h μ hm
      obtain ⟨v, -, hv⟩ := Multiset.mem_sum.mp hm
      exact (h.comp _).shifts_re_nonneg hv
    dual := by
      intro P h
      let f : Multiset ℂ →+ Multiset ℂ := ⟨⟨Multiset.map conj, by simp⟩, Multiset.map_add _⟩
      change shifts P.dual = f (shifts P)
      rw [shifts, shifts, map_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Param.locInf, ← Param.dual_comp]
      exact (h.comp _).shifts_dual
    ind := ind
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
