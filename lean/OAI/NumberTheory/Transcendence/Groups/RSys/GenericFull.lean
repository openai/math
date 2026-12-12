module

public import OAI.NumberTheory.Transcendence.Groups.RSys.FullOn
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor
import OAI.NumberTheory.Transcendence.Groups.RSys.Graph
import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup

/-!
# Fullness under genericity

A generic system keeps its group when forgetting any slots
(in particular, all of them). Thus Betti and dR rationality
suffice to recognize subobjects and morphisms.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}

lemma Generic.fullOn (h : X.Generic) (r : J → I) : X.FullOn r :=
  le_antisymm (fun g hg =>
    ((X.restrict K r).P_mul_mem_torsor g).mp
      ((X.restrict K r).zClosureOver_P_subset ((X.generic_iff_forall).mp h g hg)))
    (X.group_restrict_le le_rfl r)

lemma Generic.restrict (h : X.Generic) (r : J → I) : (X.restrict K r).Generic :=
  Eq.trans h (h.fullOn r).torsor_eq

lemma Generic.isSub_iff (h : X.Generic) (U) :
    X.IsSub U ↔
      DefinedOver ℚ (SetLike.coe U) ∧ DefinedOver K (SetLike.coe (X.dRSub U)) := by
  refine ⟨fun hU => ⟨hU.defined, hU.defined_dR⟩, fun ⟨hU, hd⟩ => ?_⟩
  rw [isSub_congr (h.fullOn Empty.elim).group_eq]
  exact ⟨hU, hd, fun i => i.elim⟩

lemma Generic.isInvariant_iff (h : X.Generic) (v : n → ℂ) :
    X.IsInvariant v ↔
      IsRationalPoint ℚ v ∧ IsRationalPoint K (X.P.val *ᵥ v) := by
  refine ⟨fun hv => ⟨hv.rat, hv.rat_dR⟩, fun ⟨hv, hd⟩ => ?_⟩
  rw [isInvariant_iff_group, (h.fullOn Empty.elim).group_eq, ← isInvariant_iff_group]
  exact .mk hv hd (fun i => i.elim)

lemma Generic.isHom_self_iff (h : X.Generic) (f : Matrix n n ℂ) :
    X.IsHom X f ↔ IsRationalPoint ℚ f ∧ IsRationalPoint K (X.dR X f) := by
  refine ⟨fun hf => ⟨hf.rat, hf.rat_dR⟩, fun ⟨hf, hd⟩ => ?_⟩
  rw [isHom_self_iff_group, (h.fullOn Empty.elim).group_eq, ← isHom_self_iff_group]
  exact ⟨hf, hd, fun i => i.elim⟩

lemma Generic.isHom_iff (h : (X.sum Y).Generic) (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧ IsRationalPoint K (X.dR Y f) := by
  rw [← isSub_matGraph_iff, h.isSub_iff, dRSub_matGraph, definedOver_matGraph_iff,
    definedOver_matGraph_iff]

end OAI.NumberTheory.Transcendence.Groups.RSys
