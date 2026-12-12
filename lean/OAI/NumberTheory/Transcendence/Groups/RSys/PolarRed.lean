module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup

/-!
# Polarization implies reductive group
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {X : RSys K I n} {i : I} {t : RSys K I Unit}

lemma Polarizable.exists_isCompl (hp : X.Polarizable i t) {U} (h : X.IsSub U) :
    ∃ V, IsCompl U V ∧ X.IsSub V := by
  obtain ⟨f, hf, he, rfl⟩ := hp.projector h
  have hid : IsIdempotentElem f.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, he]
  exact ⟨_, LinearMap.IsIdempotentElem.isCompl hid, hf.ker⟩

lemma Polarizable.reductive [StructureTheory] (hp : X.Polarizable i t) :
    Reductive X.group := by
  refine X.zClosed_group.theory.reductive_of_complement X.definedOver_group ?_
  intro U hu hs
  obtain ⟨V, hc, hv⟩ := hp.exists_isCompl (isSub_iff_group.mpr ⟨hu, hs⟩)
  exact ⟨V, hc, fun _ hg _ h => hv.stable_group hg h⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
