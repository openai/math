module

public import OAI.NumberTheory.Langlands.GraphCategory
public import OAI.NumberTheory.Langlands.RawPP.Model.Code.ShowsExact
import OAI.NumberTheory.Langlands.RawPP.Moves

/-!
# Abelianness of graph category

Use canonical group codes for nodes, with wires strict.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PP

open RawPP

variable {C : Ac} (S : PP C)

def codeAux : (U : S.Node) → S.model.Code U.box
  | .wire X => S.model.wholeCode X
  | .interval A => S.model.code A

def code (U : S.cat) : S.model.Code (Node.box U) := S.codeAux U

def catModel : ModelA S.cat where
  El U := (S.code U).El
  group _ := inferInstance
  act {U V} f := {
    toFun := (S.asGraph f).act (S.code U) (S.code V)
    map_zero' := ((S.asGraph f).shows (S.code U) (S.code V)).map_zero
    map_add' := ((S.asGraph f).shows (S.code U) (S.code V)).map_add
  }
  act_aid {U} := Graph.id_act (E := S.code U)
  act_seq {U V W} f g := Graph.seq_act (E := S.code U) (G := S.code W)
    (S.asGraph f) (S.asGraph g) (S.code V)
  act_add {U V} f g := Graph.add_act (E := S.code U) (F := S.code V) (S.asGraph f) (S.asGraph g)

private theorem good : S.catModel.Good where
  faithful := by
    intro U V f g h
    exact Graph.ext_act (S.code U) (S.code V) (r := S.asGraph f) (s := S.asGraph g) h
  hasKer := by
    intro U V f
    obtain ⟨K,i,hi,e⟩ := (S.asGraph f).hasKer
    have h := i.shows (S.code (Node.interval K)) (S.code U)
    exact ⟨Node.interval K,i,h.injective_iff.mpr hi,
      (h.exact_iff ((S.asGraph f).shows _ (S.code V))).mpr e⟩
  hasCoker := by
    intro U V f
    obtain ⟨K,p,hp,e⟩ := (S.asGraph f).hasCoker
    have h := p.shows (S.code V) (S.code (Node.interval K))
    exact ⟨Node.interval K,p,h.surjective_iff.mpr hp,
      (((S.asGraph f).shows (S.code U) (S.code V)).exact_iff h).mpr e⟩
  reflects := by
    intro U V f bij
    exact (S.asGraph f).exists_inverse (S.code U) (S.code V) bij

instance : Abel S.cat := ⟨S.catModel, (by exact S.good)⟩

theorem shows {U V : S.cat} (f : Mor U V) :
    (S.code U).Shows (S.code V) (S.asGraph f).rel (fun x => f x) :=
  (S.asGraph f).shows _ _

end OAI.NumberTheory.Langlands.PP
