module
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Batch
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Belt

/-!
# Iterating attachments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


open scoped ZeroObject

namespace Pantry

variable {R M : DGCat.{0}} [Stable R] [Stable M]
variable (d : Pantry R.triCat)

/--
Fill the next fee by attaching an allowed portion to the deficit cone.
The fee is tested on the new cone, input a candidate for the comparison.
-/
def Attaches (F : Enh R M) (H : ℕ ⥤ M.Obj) (fee : ℕ → M.Obj → Prop) : Prop :=
  ∀ n X, d.stored n X → ∀ {D : M.Obj} (_ : M.triCat.ext (F.h.obj X) (H.obj (n+1)) D),
    ∃ G D', d.portion n G ∧ M.triCat.ext (F.h.obj G) D D' ∧ fee n D'

def Eats (K : ℕ ⥤ R.Obj) : Prop :=
  ∀ n, d.stored n (K.obj n) ∧
    ∃ (G : R.Obj) (f : K.obj (n+1) ⟶ G), R.triCat.tri (K.map (stride n)) f ∧ d.portion n G

variable {d} {F : Enh R M} [StrictifyLaw]

private lemma plant {K G : R.Obj} (p : Paired F G K)
    {Z : M.Obj} {a : F.h.obj K ⟶ Z} {b : Z ⟶ F.h.obj G} (t : M.triCat.tri a b) :
    ∃ (K' : R.Obj) (f : K ⟶ K') (g : K' ⟶ G), R.triCat.tri f g ∧
      ∃ e : F.h.obj K' ≅ Z, F.h.map f ≫ e.hom = a := by
  obtain ⟨X,s⟩ := R.triCat.exists_loop G
  obtain ⟨i,u⟩ := t.rot' (s.map F.exact)
  have q : Paired F X K := ((paired_stable F K).2.susp s).mp p
  obtain ⟨j,rfl⟩ := q.bij.2 i
  obtain ⟨K',f,v⟩ := R.triCat.cone j
  obtain ⟨g,w⟩ := v.rot s
  exact ⟨K',f,g,w,(F.exact v).cone_iso u⟩

variable {H : ℕ ⥤ M.Obj} {fee : ℕ → M.Obj → Prop}

private lemma next (fresh : d.Fresh F) (h : d.Attaches F H fee)
    {n : ℕ} {K} (k : d.stored n K) (x : F.h.obj K ⟶ H.obj (n+1)) :
    ∃ K', d.stored (n+1) K' ∧
    ∃ (y : F.h.obj K' ⟶ H.obj (n+1)) (f : K ⟶ K'), F.h.map f ≫ y = x ∧
      (∃ (G : R.Obj) (g : K' ⟶ G), R.triCat.tri f g ∧ d.portion n G) ∧
      ∃ (D : M.Obj) (u : H.obj (n+1) ⟶ D), M.triCat.tri y u ∧ fee n D := by
  obtain ⟨_,v,t⟩ := M.triCat.cone x
  obtain ⟨G,D,p,⟨_,b,w⟩,e⟩ := h n K k t.ext
  obtain ⟨Z,a,t'⟩ := M.triCat.fiber (v ≫ b)
  obtain ⟨i,_,r,s,_⟩ := t.coct w t'
  obtain ⟨K',f,g,u,l,m⟩ := plant (fresh.pair p k) r
  refine ⟨K', .mid u.ext (d.stored_next k) (d.portion_stored p), l.hom ≫ a, f,
    by rw [← Category.assoc,m,s], ⟨G,g,u,p⟩, D, v ≫ b, ?_, e⟩
  exact t'.of_iso l.symm (.refl _) (.refl _) (by simp) (by simp)

omit [StrictifyLaw] in
private lemma linked {S : ℕ → Type} (x : S 0) (r : ∀ n, S n → S (n+1) → Prop)
    (h : ∀ n y, ∃ z, r n y z) : ∃ u : ∀ n, S n, ∀ n, r n (u n) (u (n+1)) := by
  choose f h using h
  exact ⟨Nat.rec x f,fun n => h n _⟩

lemma iterate (fresh : d.Fresh F) (h : d.Attaches F H fee) :
    ∃ (K : ℕ ⥤ R.Obj) (x : K ⋙ F.h ⟶ H), d.Eats K ∧
      ∀ n, ∃ (D : M.Obj) (u : H.obj (n+1) ⟶ D),
        M.triCat.tri (x.app (n+1)) u ∧ fee n D := by
  let S n := Σ t : {X // d.stored n X}, F.h.obj t.1 ⟶ H.obj n
  obtain ⟨w,b⟩ := linked (S := S) ⟨⟨_,.zero⟩,0⟩
    (fun n x y => ∃ f : x.1.1 ⟶ y.1.1, F.h.map f ≫ y.2 = x.2 ≫ H.map (stride n) ∧
      (∃ (G : R.Obj) (g : y.1.1 ⟶ G), R.triCat.tri f g ∧ d.portion n G) ∧
      ∃ (D : M.Obj) (u : H.obj (n+1) ⟶ D), M.triCat.tri y.2 u ∧ fee n D)
    (fun n x => by
      obtain ⟨Y,k,y,u⟩ := next fresh h x.1.2 (x.2 ≫ H.map (stride n))
      exact ⟨⟨⟨Y,k⟩,y⟩,u⟩)
  choose f e p c using b
  refine ⟨Functor.ofSequence f, NatTrans.ofSequence (fun n => (w n).2) (fun n => by
    rw [Functor.comp_map,Functor.ofSequence_map_homOfLE_succ]
    exact e n), fun n => ⟨(w n).1.2,?_⟩,c⟩
  rw [show stride n = homOfLE (Nat.le_succ n) from rfl,
    Functor.ofSequence_map_homOfLE_succ]
  exact p n

lemma brew {Y : ℕ ⥤ R.Obj} (u : H ⟶ Y ⋙ F.h)
    (fresh : d.Fresh F) (toY : d.FreshTo F Y)
    (h : d.Attaches F H fee) :
    ∃ (K : ℕ ⥤ R.Obj) (k : K ⟶ Y) (x : K ⋙ F.h ⟶ H), d.Eats K ∧
      x ≫ u = Functor.whiskerRight k F.h ∧
      ∀ n, ∃ (D : M.Obj) (b : H.obj (n+1) ⟶ D),
        M.triCat.tri (x.app (n+1)) b ∧ fee n D := by
  obtain ⟨K,x,e,w⟩ := iterate fresh h
  choose k ek using fun n => (toY.bij (e n).1 n).2 ((x ≫ u).app n)
  refine ⟨K,NatTrans.ofSequence k (fun n => ?_), x,e, by ext n; exact (ek n).symm,w⟩
  apply (toY.bij (e n).1 _).1
  rw [F.h.map_comp,F.h.map_comp,ek,ek]
  exact (x ≫ u).naturality _

end Pantry

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
