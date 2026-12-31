module

public import OAI.NumberTheory.Langlands.DG.Strictify
public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.BaseChange
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Tip

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Model

variable {D E : DGCat.{0}}

/-- A strict fibrant replacement of an enhanced functor. -/
structure Model (p : Enh D E) where
  R : DGCat.{0}
  [stable : Stable R]
  u : Strict R D
  q : Strict R E
  weak : u.QEquiv
  fib : q.Fib
  comp : p.comp u.enh ≅ q.enh

attribute [instance] Model.stable

lemma model [StrictifyLaw] [Stable D] [Stable E] (p : Enh D E) :
    Nonempty (Model p) := by
  obtain ⟨_,_,_,_,w,f,⟨e⟩⟩ := StrictifyLaw.strictify p
  exact ⟨⟨_,_,_,w,f,e⟩⟩

namespace Model

variable {p : Enh D E} (r : Model p)

lemma compatible : Nonempty (r.u.h ⋙ p.h ≅ r.q.h) := by
  rw [← r.u.enh_h, ← r.q.enh_h, ← DGCat.Obj.comp_h]
  exact ⟨isoH r.comp⟩

lemma compatible_post (K : Shape) :
    Nonempty ((r.u.post K).h ⋙ (p.post K).h ≅ (r.q.post K).h) := by
  rw [← (r.u.post K).enh_h, ← (r.q.post K).enh_h,
    ← Strict.enh_post, ← Strict.enh_post, ← DGCat.Obj.comp_h, ← DGCat.Obj.comp_post]
  exact ⟨isoH ((postFunctor K _ _).h.mapIso r.comp)⟩

lemma conservative (hp : p.h.ReflectsIsomorphisms) : r.q.h.ReflectsIsomorphisms := by
  obtain ⟨e⟩ := r.compatible
  have := r.weak.isEquivalence
  exact reflectsIsomorphisms_of_iso e

lemma compatible_obj {K : Shape} (x : Diag K r.R) :
    Nonempty (p.comp (r.u.enh.comp x) ≅ (r.q.post K).obj x) := by
  rw [Strict.enh_comp]
  exact ⟨(r.compatible_post K).some.app x⟩

end Model

end Model

section Raise

namespace Model

open Shape

variable {D E : DGCat.{0}} {p : Enh D E} (r : Model p)
  (hp : p.h.ReflectsIsomorphisms)

lemma target {x : Diag arrow E} (h : Target p.h x.arr) :
    Raise r.q (one.atVertex (K := arrow) true) x := by
  intro a e
  obtain ⟨y,j,w⟩ := (h.change r.weak.isEquivalence r.compatible).strict r.fib (a.ob one.v)
    (congrArg (fun b => b.ob one.v) e)
  exact ⟨y,one.ext j,w⟩

include hp

lemma cons ⦃X Y : r.R.Obj⦄ (f : X ⟶ Y) (i : IsIso (r.q.h.map f)) : IsIso f := by
  have := r.conservative hp
  exact isIso_of_reflects_iso _ r.q.h

lemma marks {K : Shape} (M : K.Marks) (x : Diag M.add E) :
    Raise r.q M.incl x :=
  raise_marks (r.cons hp) M x

lemma tip_source {G : Graph} {x : Diag (Tip.roof G true) E}
    (h : Source (p.post G.shape).h ((Tip.read G true E).obj x).arr) :
    Raise r.q (Tip.along G true false) x := by
  intro a e
  apply Tip.rise G true _ (r.cons hp)
  exact (h.change (r.weak.post _).isEquivalence (r.compatible_post _)).strict
    (r.fib.post _) a (e.trans (Tip.side_read ..))

lemma tip_target {G : Graph} {x : Diag (Tip.roof G false) E}
    (h : Target (p.post G.shape).h ((Tip.read G false E).obj x).arr) :
    Raise r.q (Tip.along G false true) x := by
  intro a e
  apply Tip.rise G false _ (r.cons hp)
  exact (h.change (r.weak.post _).isEquivalence (r.compatible_post _)).strict
    (r.fib.post _) a (e.trans (Tip.side_read ..))

end Model

end Raise

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
