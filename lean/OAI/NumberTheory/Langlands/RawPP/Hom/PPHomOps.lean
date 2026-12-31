module

public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.RawPP.PPOps

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

variable {C : Ac} {S T : RawPP C} (f : S.Hom T) {a b c : C}

@[simp] theorem app_prod (p : S.pred a) (q : S.pred b) :
    f (S.prod p q) = T.prod (f p) (f q) := by simp [prod]

@[simp] theorem app_graph (u : Mor a b) :
    f (S.graph u) = T.graph u := by simp [graph]

@[simp] theorem app_seq (r : S.pred (bip a b)) (t : S.pred (bip b c)) :
    f (S.seq r t) = T.seq (f r) (f t) := by simp [seq]

@[simp] theorem app_rev (r : S.pred (bip a b)) :
    f (S.rev r) = T.rev (f r) := by simp [rev]

@[simp] theorem app_image (r : S.pred (bip a b)) (p : S.pred a) :
    f (S.image r p) = T.image (f r) (f p) := by simp [image]

@[simp] theorem app_dom (r : S.pred (bip a b)) :
    f (S.dom r) = T.dom (f r) := by simp [dom]

@[simp] theorem app_ran (r : S.pred (bip a b)) :
    f (S.ran r) = T.ran (f r) := by simp [ran]

@[simp] theorem app_ker (r : S.pred (bip a b)) :
    f (S.ker r) = T.ker (f r) := by simp [ker]

@[simp] theorem app_mulVal (r : S.pred (bip a b)) :
    f (S.mulVal r) = T.mulVal (f r) := by simp [mulVal]

end OAI.NumberTheory.Langlands.RawPP.Hom
