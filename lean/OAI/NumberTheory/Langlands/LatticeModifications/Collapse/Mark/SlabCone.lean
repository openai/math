module

public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.PriceDefs
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Cone of a mark

For slab pricing. Take a cone before restricting to packets.
If a representation knocks out the mark, high phase bound on the
cone representation implies high bound on the translated one.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open DG CategoryTheory

variable {A B : DGCat.{0}} [Stable A] [Stable B]

def SlabCone (m : Mark A) (F : Enh A A) : Prop :=
  ∃ f : m.T ⟶ F, (A ⇉ A).triCat.tri m.s f

lemma slabCone (m : Mark A) : ∃ F, m.SlabCone F :=
  (A ⇉ A).triCat.cone m.s

variable {m : Mark A} {F : Enh A A}

lemma SlabCone.vertex (h : m.SlabCone F) (a : A.Obj) :
    ∃ f : m.obj a ⟶ F.ob a, A.triCat.tri (m.arrow a) f :=
  let ⟨_,t⟩ := h
  ⟨_,(vert (K := A.bar) A a).exact t⟩

private lemma split_high {C : TriCat.{0}} {P : Price C} {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) (e : f = 0)
    {p} (x : P.High p Z) : P.High p Y :=
  P.high_of_orth fun _ l _ => t.desc_zero (P.orth x l) (by rw [e,Limits.zero_comp])

lemma SlabCone.high (h : m.SlabCone F)
    {P : Price (A ⇉ B).triCat} {X : Enh A B}
    (k : (X.post A.bar).h.map m.s = 0)
    {p} (x : P.High p (X.comp F)) : P.High p (X.comp m.T) := by
  obtain ⟨_,t⟩ := h
  exact split_high ((X.post A.bar).exact t) k x

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
