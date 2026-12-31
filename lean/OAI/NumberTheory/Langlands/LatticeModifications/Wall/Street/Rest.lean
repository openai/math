module

public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

lemma still {x y : X A} {a} (h : (GD.discrete X).Edge a x y) : x = y := h.src.symm.trans h.tgt

def play (M : QC X) {x y : X A} (e : x = y) :
    M.obj x →ₗ[A] M.obj y :=
  e ▸ (LinearMap.id : M.obj x →ₗ[A] M.obj x)

def stillness (M : QC X) : EQC (GD.discrete X) where
  val := M
  act h := play M (still h)
  act_bij h := by cases still h; exact Function.bijective_id
  act_act h i _ _ _ := by cases still h; cases still i; rfl
  map_act _ h h' _ _ _ _ := by cases still h; cases still h'; rfl

def rest (M : QC.Line X) : ELine (GD.discrete X) :=
  ⟨stillness M.sheaf, M.isLine⟩

lemma rest_act (M : QC.Line X) {x y : X A} {a} (h : (GD.discrete X).Edge a x y) m :
    (rest M).sheaf.act h m = M.sheaf.map (𝟙 _) ((X.map_id x).trans (still h)) m := by
  cases still h
  exact (M.sheaf.map_id _ _).symm

private lemma uniq (M : EQC (GD.discrete X))
    {x y : X A} {a} (h : (GD.discrete X).Edge a x y) :
    M.act h = play M.val (still h) := by
  cases still h
  ext v
  exact (M.act_bij h).injective (M.act_act h h h rfl _)

private lemma extend {M N : EQC (GD.discrete X)}
    (h : M.val = N.val) : M = N := by
  obtain ⟨m,a,ha,ia,ja⟩ := M
  obtain ⟨n,b,hb,ib,jb⟩ := N
  change m = n at h
  subst n
  have w : @a = @b := by
    funext _ _ _ _ e
    exact (uniq ⟨m,a,ha,ia,ja⟩ e).trans (uniq ⟨m,b,hb,ib,jb⟩ e).symm
  cases w
  rfl

lemma rest_eq {M : QC.Line X} {N : ELine (GD.discrete X)}
    (h : M.sheaf = N.sheaf.val) : rest M = N := by
  have e : (rest M).sheaf = N.sheaf := extend h
  generalize rest M = L at *
  cases L; cases N; cases e; rfl

lemma rest_dual (M : QC.Line X) :
    rest M.dual = (rest M).dual := rest_eq rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
