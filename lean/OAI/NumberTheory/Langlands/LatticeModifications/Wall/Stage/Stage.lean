module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Equivariant stages

These are raw equivariant spaces. We impose geometric conditions,
in particular a projectivity requirement, separately.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape

variable {R : Roster} {S : Shape R}
variable {X Y : Space R.k} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs}
variable {l m : ℕ∞}

structure Stage (P : Reframe l q) where
  space : Space R.k
  map : space ⟶ X
  input : space ⟶ S.inputs
  act : Reframe l input
  equivariant : act.Equivariant P map

namespace Stage

variable {P : Reframe l q} {Q : Reframe m r}

def trivial (P : Reframe l q) : Stage P :=
  ⟨_, 𝟙 _, _, P, P.equivariant_id⟩

def comp (A : Stage P) (B : Stage A.act) : Stage P :=
  ⟨_, B.map ≫ A.map, _, B.act, B.equivariant.trans A.equivariant⟩

abbrev gd (A : Stage P) : GD A.space := A.act.gd

def gdMap (A : Stage P) : GD.Map A.gd P.gd A.map := A.equivariant.map

open Space

variable (B : Stage Q) {f : X ⟶ Y} (hf : P.Equivariant Q f)

include hf

lemma pull_inputs {A : R.Alg} (x : (pb B.map f) A) :
    B.input.app x.val.1 = q.app x.val.2 :=
  (B.equivariant.inputs _).symm.trans ((congrArg _ x.2).trans (hf.inputs _))


def pullAct : Reframe l (pb.snd B.map f ≫ q) where
  act a x h :=
    ⟨(B.act.act (Actor.lower hf.le a) x.val.1 (by rw [pull_inputs B hf x]; exact h.lower _),
      P.act a x.val.2 h),
      (B.equivariant.act ..).trans
        ((Q.act_congr rfl x.2).trans (hf.action ..).symm)⟩
  app_act _ _ _ := P.app_act ..
  map_act _ _ _ _ := Subtype.ext (Prod.ext
    ((B.act.map_act ..).trans (B.act.act_congr (Actor.lower_map ..).symm rfl))
    (P.map_act ..))
  act_one x := Subtype.ext (Prod.ext
    ((B.act.act_congr (map_one _) rfl).trans (B.act.act_one _))
    (P.act_one _))
  act_mul _ _ x ha hb := Subtype.ext (Prod.ext
    ((B.act.act_congr (map_mul ..) rfl).trans (B.act.act_mul _ _ _ (by
      rw [pull_inputs B hf x]; exact ha.lower _) _))
    (P.act_mul _ _ _ ha hb))


def pull : Stage P :=
  ⟨_, pb.snd B.map f, _, B.pullAct hf,
   Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)⟩

def pullMap : (B.pull hf).space ⟶ B.space := pb.fst B.map f

lemma pull_equivariant : (B.pull hf).act.Equivariant B.act (B.pullMap hf) where
  le := hf.le
  inputs := B.pull_inputs hf
  action _ _ _ := rfl

lemma pull_comm : B.pullMap hf ≫ B.map = (B.pull hf).map ≫ f :=
  pb.condition ..

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
