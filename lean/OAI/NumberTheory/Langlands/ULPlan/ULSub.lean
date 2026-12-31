module

public import OAI.NumberTheory.Langlands.DepthUL

/-!
# Some subquotient witnesses in measured steps

Collect literal interval representatives and comparison isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
    [Serre.Available.{max u v}] (P : ULPlan U C)
    (X : P.cat) (s : ∀ i, Sb (X.rep i))

/-- Literal submodule representative. -/
@[instance_reducible]
def literalSub : P.cat :=
  P.obj (fun i => (s i).obj)
    (P.ok_monic (fun i => (s i).incl) (fun i => (s i).incl_monic) (P.ok_rep X))

/-- Literal quotient representative. -/
@[instance_reducible]
def literalQuo : P.cat :=
  P.obj (fun i => (s i).quot)
    (P.ok_epic (fun i => (s i).proj) (fun i => (s i).proj_epic) (P.ok_rep X))

def literalIncl : Mor (P.literalSub X s) X :=
  P.map _ _ fun i => (s i).incl

def literalProj : Mor X (P.literalQuo X s) :=
  P.map _ _ fun i => (s i).proj

theorem range_literalIncl : (P.literalIncl X s).range = P.sub X s := by
  rw [literalIncl, ← P.sub_range]
  exact P.sub_congr _ fun i => (s i).range_incl

theorem ker_literalProj : (P.literalProj X s).ker = P.sub X s := by
  rw [literalProj, ← P.sub_ker]
  exact P.sub_congr _ fun i => (s i).ker_proj

theorem literalIncl_monic : (P.literalIncl X s).Monic := by
  rw [Mor.monic_iff_ker, literalIncl, ← P.sub_ker, ← P.sub_bot]
  exact P.sub_congr _ fun i => (s i).incl_monic.ker

theorem literalProj_epic : (P.literalProj X s).Epic := by
  rw [Mor.epic_iff_range, literalProj, ← P.sub_range, ← P.sub_top]
  exact P.sub_congr _ fun i => (s i).proj_epic.range

def literalSubIso : IsoA (P.literalSub X s) (P.sub X s).obj :=
  (P.literalIncl_monic X s).iso (P.sub X s).incl_monic
    ((P.range_literalIncl X s).trans (P.sub X s).range_incl.symm)

def literalQuoIso : IsoA (P.literalQuo X s) (P.sub X s).quot :=
  (P.literalProj_epic X s).iso (P.sub X s).proj_epic
    ((P.ker_literalProj X s).trans (P.sub X s).ker_proj.symm)

theorem literalSubIso_incl :
    (P.literalSubIso X s).hom ≫ₐ (P.sub X s).incl = P.literalIncl X s :=
  Mor.Monic.iso_hom ..

theorem literalProj_iso :
    P.literalProj X s ≫ₐ (P.literalQuoIso X s).hom = (P.sub X s).proj :=
  Mor.Epic.iso_hom ..

end OAI.NumberTheory.Langlands.ULPlan
