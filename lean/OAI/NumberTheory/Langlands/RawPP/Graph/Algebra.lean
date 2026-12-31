module

public import OAI.NumberTheory.Langlands.RawPP.Model.ShowsOps

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Graph

universe u

variable {C : Ac.{u}} {S : PP C} {M : Model.{u,u} S.toRawPP}
  {X Y Z : C} {A : S.Box X} {B : S.Box Y} {D : S.Box Z}
  {E : M.Code A} {F : M.Code B} {G : M.Code D}
  {W : C} {P : S.Box W}

local notation "c₀" => S.model.code

instance : Zero (S.Graph A B) :=
  ⟨⟨S.zeroGraph A B, (Model.Code.shows_zero (E := c₀ A) (F := c₀ B)).maps⟩⟩

instance : Add (S.Graph A B) :=
  ⟨fun r s => ⟨S.addGraph r.rel s.rel,
    ((r.shows (c₀ A) (c₀ B)).add (s.shows _ _)).maps⟩⟩

instance : Neg (S.Graph A B) :=
  ⟨fun r => ⟨S.negGraph r.rel, (r.shows (c₀ A) (c₀ B)).neg.maps⟩⟩

def seq (r : S.Graph A B) (s : S.Graph B D) : S.Graph A D :=
  ⟨S.seq r.rel s.rel, ((r.shows (c₀ A) (c₀ B)).seq (s.shows _ (c₀ D))).maps⟩

@[simp] theorem zero_act (u : E.El) : (0 : S.Graph A B).act E F u = 0 :=
  congrFun (((0 : S.Graph A B).shows E F).unique_fun Model.Code.shows_zero) u

@[simp] theorem add_act (r s : S.Graph A B) (u : E.El) :
    (r+s).act E F u = r.act E F u + s.act E F u :=
  congrFun (((r+s).shows E F).unique_fun ((r.shows E F).add (s.shows E F))) u

@[simp] theorem neg_act (r : S.Graph A B) (u : E.El) : (-r).act E F u = -r.act E F u :=
  congrFun (((-r).shows E F).unique_fun (r.shows E F).neg) u

theorem seq_act (r : S.Graph A B) (s : S.Graph B D) (F : M.Code B) (u : E.El) :
    (r.seq s).act E G u = s.act F G (r.act E F u) :=
  congrFun (((r.seq s).shows E G).unique_fun ((r.shows E F).seq (s.shows F G))) u

instance : AddCommGroup (S.Graph A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add _ := ext_act (c₀ A) (c₀ B) (by simp)
  add_zero _ := ext_act (c₀ A) (c₀ B) (by simp)
  neg_add_cancel _ := ext_act (c₀ A) (c₀ B) (by simp)
  add_comm _ _ := ext_act (c₀ A) (c₀ B) (by simp [add_comm])
  add_assoc _ _ _ := ext_act (c₀ A) (c₀ B) (by simp [add_assoc])

theorem seq_assoc (r : S.Graph A B) (s : S.Graph B D) (t : S.Graph D P) :
    (r.seq s).seq t = r.seq (s.seq t) := by
  refine ext_act (c₀ A) (c₀ P) fun _ => ?_
  rw [seq_act _ _ (c₀ D), seq_act _ _ (c₀ B), seq_act _ _ (c₀ B), seq_act _ _ (c₀ D)]

theorem seq_add (r : S.Graph A B) (s t : S.Graph B D) :
    r.seq (s+t) = r.seq s + r.seq t := by
  refine ext_act (c₀ A) (c₀ D) fun _ => ?_
  simp only [seq_act _ _ (c₀ B), add_act]

theorem add_seq (r s : S.Graph A B) (t : S.Graph B D) :
    (r+s).seq t = r.seq t + s.seq t := by
  refine ext_act (c₀ A) (c₀ D) fun _ => ?_
  simp only [seq_act _ _ (c₀ B), add_act, (t.shows (c₀ B) (c₀ D)).map_add]

end OAI.NumberTheory.Langlands.RawPP.Graph
