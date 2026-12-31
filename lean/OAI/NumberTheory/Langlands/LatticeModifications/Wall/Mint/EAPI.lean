module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher
public import OAI.NumberTheory.Langlands.AG.PushPull
import OAI.NumberTheory.Langlands.AG.EO.Descent

/-! # EO pulls in Mint -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG _root_.CategoryTheory Space

namespace Node

variable {k : Type} [Field k] {X Y : Node k}

lemma support (X : Node k) : EO.Support X.gd X.cap :=
  ⟨X.closed,X.stable⟩

lemma Roof.strict_forget (r : Roof X Y) : r.forget.Strict := rfl

variable [ChowBM k] [Biv (Space k)]

def Map.pull (u : Map X Y) : Y.E →ₗ[ℚ] X.E := EO.pullLE u.map u.sub

lemma Map.Agrees.pull_eq {u v : Map X Y} (h : u.Agrees v) : u.pull = v.pull :=
  EO.pullLE_eq Y.support h.some u.sub v.sub

variable (r : Roof X Y)

def Roof.eEquiv : X.E ≃ₗ[ℚ] r.domain.E :=
  LinearEquiv.ofBijective (EO.pull r.forget.map r.strict_forget) (EO.pull_restrict r.surj)

def Roof.pull : Y.E →ₗ[ℚ] X.E :=
  r.eEquiv.symm.toLinearMap.comp r.leg.pull

end Node
open Node

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)]

class EAPI : Prop where
  pull_refl {X : Node k} (α : X.E) : (Map.refl X).pull α = α
  pull_trans {X Y Z : Node k} (u : Map X Y) (v : Map Y Z) (α : Z.E) :
    (u.trans v).pull α = u.pull (v.pull α)
  pull_eq {X Y : Node k} {u : Map X Y} (h : u.Strict) : u.pull = EO.pull u.map h
  pull_part {X Y : Node k} (u : Map X Y) (i) (α : Y.E) :
    u.pull (EO.part i α) = EO.part i (u.pull α)

lemma eAPI [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)]
    [HomogeneousSeeds (Space k)] : EAPI k where
  pull_refl := EO.pullLE_refl (support _) _
  pull_trans {X Y Z} u v := EO.pullLE_trans Z.support Y.support X.support _ _ u.sub v.sub _
  pull_eq h := LinearMap.ext (EO.pullLE_of_eq (support _) _ h)
  pull_part u i α := (EO.part_pullLE (support _) (support _) _ u.sub i α).symm

namespace Node

alias Map.pull_refl := EAPI.pull_refl
alias Map.pull_trans := EAPI.pull_trans
alias Map.Strict.pull_eq := EAPI.pull_eq
alias Map.pull_part := EAPI.pull_part

variable {k} [EAPI k] {X Y Z : Node k}

namespace Roof

variable (r : Roof X Y)

lemma eEquiv_apply (α : X.E) : r.eEquiv α = r.forget.pull α := by
  rw [r.strict_forget.pull_eq]
  rfl

lemma pull_spec (α : Y.E) : r.forget.pull (r.pull α) = r.leg.pull α := by
  rw [← eEquiv_apply]
  exact r.eEquiv.apply_symm_apply _

lemma pull_ext {α β : X.E} (h : r.forget.pull α = r.forget.pull β) : α = β := by
  apply r.eEquiv.injective
  rwa [eEquiv_apply,eEquiv_apply]

lemma pull_part (i) (α : Y.E) : r.pull (EO.part i α) = EO.part i (r.pull α) := by
  apply r.pull_ext
  rw [pull_spec,Map.pull_part,Map.pull_part,pull_spec]

lemma Over.pull {r : Roof X Y} {v : Map Z X} {w : Map Z Y} (h : r.Over v w)
    (α : Y.E) : v.pull (r.pull α) = w.pull α := by
  obtain ⟨a,hv,hw⟩ := h
  rw [← hv.pull_eq,← hw.pull_eq,Map.pull_trans,r.pull_spec,Map.pull_trans]

end Roof

lemma Map.pull_roof (u : Map X Y) (α : Y.E) : u.roof.pull α = u.pull α := by
  apply u.roof.pull_ext
  rw [Roof.pull_spec,← Map.pull_trans]
  rfl

lemma Roof.pull_refl (α : X.E) : (refl X).pull α = α :=
  (Map.pull_roof _ _).trans (Map.pull_refl _)

end Node
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
