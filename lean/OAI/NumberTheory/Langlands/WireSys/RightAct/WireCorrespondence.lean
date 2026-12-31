module

public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Galois correspondence interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac


variable {C : Ac} [Tensor C] {S : WireSys C}
  {G : Type*} [Group G] (a : S.RightAct G)

/-- Pointwise stabilizer of a subsystem (fix each of its cuts). -/
def fixer (U : S.Sub) : Subgroup G where
  carrier := {g | ∀ ⦃X⦄ (p : S.pred X), U.mem p → a.act g p = p}
  one_mem' := fun _ _ _ => a.act_one_app _
  mul_mem' hx hy _ p hp := by rw [act_mul_app, hx p hp, hy p hp]
  inv_mem' hx _ p hp := (congrArg _ (hx p hp).symm).trans (act_inv_act ..)

theorem subset_fixer_iff (s : Set G) (U : S.Sub) : s ⊆ a.fixer U ↔ U ≤ a.fix s :=
  ⟨fun h _ p hp _ hg => h hg p hp, fun h g hg _ _ hp => h hp g hg⟩

/-- The embedding property. Consider an intermediate system `R` (`i` embeds into
`S`) and embedding `f` into a larger (independent) wire system containing `S`
(via `j`). Assume every invariant cut lies in `R` and has the same image in the
larger system via `f` as via `j`. Then `f` is induced by a group element. -/
def Extends : Prop :=
  ∀ {R T : WireSys C} [T.Independent] {i : R.Emb S} {j : S.Emb T} {f : R.Emb T},
    a.fix Set.univ ≤ i.image ((j.comp i).eqLocus f) →
    ∃ g, j.comp ((a.act g).comp i) = f

variable [TopologicalSpace G]


/-- Galois correspondence between closed subgroups and attained intermediate
subsystems. Also includes the embedding property. -/
structure Correspondence : Prop where
  fix_anti : Antitone a.fix
  attained (s : Set G) : (a.fix s).sys.Attained
  closed (U : S.Sub) : IsClosed (a.fixer U : Set G)
  fixer_fix (H : Subgroup G) (h : IsClosed (H : Set G)) : a.fixer (a.fix H) = H
  fix_fixer (U : S.Sub) (h : a.fix Set.univ ≤ U) (hu : U.sys.Attained) :
    a.fix (a.fixer U) = U
  embeddings : a.Extends

end OAI.NumberTheory.Langlands.WireSys.RightAct
