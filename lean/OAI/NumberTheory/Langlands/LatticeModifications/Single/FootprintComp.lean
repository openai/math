module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Rosebud
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint

/-!
# Compose footprints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open scoped Ac

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}

variable {e : Spool f U} {c : Seal.Mode}
  {F G F' G' : Face} {m n : f.records I}
  {u v u' v' : Qty → Prop} {Z : Type}

variable (x : Bare e F m c u) (y : Bare e G m c v)
  (X : Bare e F' n c u') (Y : Bare e G' n c v')

variable {x y X Y}
  {gx : x.O.venue.C ⟶ X.O.venue.C} {gy : y.O.venue.C ⟶ Y.O.venue.C}
  {d : Deal x.hall y.hall Z} {D : Deal X.hall Y.hall Z}

variable {F'' G'' : Face} {u'' v'' : Qty → Prop} {o : f.records I}
  {X' : Bare e F'' o c u''} {Y' : Bare e G'' o c v''}
  {gx' : X.O.venue.C ⟶ X'.O.venue.C} {gy' : Y.O.venue.C ⟶ Y'.O.venue.C}
  {D' : Deal X'.hall Y'.hall Z}

lemma Present.trans (s : Present x X) (t : Present X X') : Present x X' := by
  intro i
  obtain ⟨k,h⟩ := s i
  obtain ⟨k',h'⟩ := t k
  exact ⟨k',h.trans h'⟩

private def EyeLift.seq (p : EyeLift x X gx) (q : EyeLift X X' gx') :
    EyeLift x X' (gx ≫ gx') where
  present := p.present.trans q.present
  flick := p.flick.seq q.flick
  enhancement := p.enhancement.seq q.enhancement
  keeps i k' τ := ∃ k δ ε, p.keeps i k δ ∧ q.keeps k k' ε ∧ τ = δ.trans ε
  lift i k' eq := by
    obtain ⟨k,w⟩ := p.present i
    obtain ⟨δ,h⟩ := p.lift i k w
    obtain ⟨ε,h'⟩ := q.lift k k' (w.symm.trans eq)
    exact ⟨δ.trans ε,k,δ,ε,h,h',rfl⟩
  width := by
    rintro _ _ _ ⟨_,_,_,h,g,_⟩
    exact (p.width h).trans (q.width g)
  glow := by
    rintro i k' _ ⟨k,δ,ε,h,g,rfl⟩
    exact Album.Glows.seq (δ := δ) (ε := ε) (p.glow h) (q.glow g)

lemma Footprint.trans (h : Footprint x y X Y gx gy d D)
    (h' : Footprint X Y X' Y' gx' gy' D D') :
    Footprint x y X' Y' (gx ≫ gx') (gy ≫ gy') d D' := by
  obtain ⟨p,q,g⟩ := h
  obtain ⟨p',q',g'⟩ := h'
  refine ⟨p.seq p',q.seq q',?_⟩
  rintro _ _ _ _ _ _ ⟨_,_,_,i,i',rfl⟩ ⟨_,_,_,j,j',rfl⟩
  obtain ⟨m,s⟩ := g i j
  obtain ⟨m',s'⟩ := g' i' j'
  exact ⟨m.trans m', fun ω => (s ω).trans (s' ω)⟩

lemma EyeLift.turn [IsIso gx] (p : EyeLift x X gx) (s : Present X x) :
    ∃ q : EyeLift X x (inv gx),
      ∀ {i k δ}, q.keeps k i δ → p.keeps i k δ.symm := by
  obtain ⟨g,h⟩ := p.flick.turn
  exact ⟨{
    present := s
    flick := g
    enhancement := p.enhancement.turn
    keeps k i δ := p.keeps i k δ.symm
    lift k i w := by
      obtain ⟨δ,j⟩ := p.lift i k w.symm
      exact ⟨δ.symm,j⟩
    width j := (p.width j).symm
    glow {k i δ} j :=
      Album.Glows.back (δ := δ.symm) (p.glow j) h
  }, fun j => j⟩

lemma Footprint.symm [IsIso gx] [IsIso gy] (h : Footprint x y X Y gx gy d D)
    (s : Present X x) (t : Present Y y) :
    Footprint X Y x y (inv gx) (inv gy) D d := by
  obtain ⟨p,q,g⟩ := h
  obtain ⟨a,u⟩ := p.turn s
  obtain ⟨b,v⟩ := q.turn t
  exact ⟨a,b,fun i j =>
    let r := g (u i) (v j)
    ⟨r.1.symm, fun ω => (r.2 ω).symm⟩⟩

lemma Footprint.of_leg
    {uX : x.O.venue.C ⟶ X'.O.venue.C} {uY : y.O.venue.C ⟶ Y'.O.venue.C}
    (h : Footprint x y X' Y' uX uY d D') (j : Footprint X Y X' Y' gx' gy' D D')
    (a : IsIso gx') (b : IsIso gy') (s : Present X' X) (t : Present Y' Y)
    (p : gx ≫ gx' = uX) (q : gy ≫ gy' = uY) :
    Footprint x y X Y gx gy d D := by
  subst uX uY
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using h.trans (j.symm s t)

lemma Footprint.swap (h : Footprint x y X Y gx gy d D) :
    Footprint y x Y X gy gx d.swap D.swap := by
  obtain ⟨p,q,s⟩ := h
  refine ⟨q,p,?_⟩
  intro _ _ _ _ _ _ a b
  obtain ⟨m,t⟩ := s b a
  refine ⟨m,?_⟩
  intro ω
  simp only [Deal.swap, IsoA.pull_eq_push, tBraid_inv,
    AF.sub_push_of_monic _ (tBraid _ _).hom_monic]
  exact (t ω).swap

end OAI.NumberTheory.Langlands.LatticeModifications.Single
