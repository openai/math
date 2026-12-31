module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Anvil
public import OAI.NumberTheory.Langlands.Price.Scripts

/-! # Conjugacies from ringing -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG

noncomputable section

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {R X Y Z : DGCat.{0}}
variable {A : Type} [SmallCategory A]
variable {I : Type*} {d : Filter I} [d.NeBot]
  {p : Buzz d X} {q : Buzz d Y}
variable [Stable X] [Stable Y]
  {r : A ⥤ R.Obj} {j : Enh R X}
  {P : Price X.triCat} {Q : Price Y.triCat}

private lemma plays {F G : Enh X Y}
    (bp : P.DirectComplete) (bq : Q.DirectComplete)
    (b : P.MapBounded Q F.h)
    (e : ∀ x, F.ob x ≅ G.ob x) :
    seq.Realizes (P.Pres j) j G := by
  refine Price.MapBounded.realizes_pres ?_ bp bq
  obtain ⟨⟨d,h⟩,K,m⟩ := b
  exact ⟨⟨d, fun _ _ x _ r => Q.high_iso (h.ge x r) (e _),
      fun _ _ x => Q.low_iso (h.low x) (e _)⟩,
    ⟨K, fun x => (Q.mass_iso (e x)).symm.le.trans (m x)⟩⟩

local notation "v" a:max => j.ob (r.obj a)

theorem allegro {F : Enh X Y}
    (c : Control R Y r) (up : seq.ScriptUP (P.Pres j) j Y)
    (bp : P.DirectComplete) (bq : Q.DirectComplete)
    (b : P.MapBounded Q F.h)
    (n : ∀ a a', Y.NoNeg (F.ob (v a)) (F.ob (v a')))
    (h : ∀ a, p.flit.Rings q.flit F.h (v a)) : p.Echo q F.h := by
  obtain ⟨e, k⟩ := backBeat (F := F.comp p.a) (G := q.a.comp F) c up
    (plays bp bq b (fun x => F.h.mapIso (p.like x)))
    (plays bp bq b (fun x => q.like (F.ob x)))
    (Buzz.one (F := F) (p := p) (q := q) (r ⋙ j.h) n h)
  exact Buzz.hear e k

variable {B : Type} [SmallCategory B]

theorem allegro_parts {F : Enh X (Z ⇉ Y)}
    (c : Control R (Z ⇉ Y) r) (up : seq.ScriptUP (P.Pres j) j (Z ⇉ Y))
    (bp : P.DirectComplete) (bq : Q.DirectComplete)
    (b : ∀ z, P.MapBounded Q (part F z).h)
    (l : B ⥤ Z.Obj) (hot : A → B → Prop)
    (cr : ByRows (Y := Y) l hot)
    (n : ∀ a a' b b', hot a b → hot a' b' →
      Y.NoNeg ((part F (l.obj b)).ob (v a)) ((part F (l.obj b')).ob (v a')))
    (h : ∀ a b, hot a b → p.flit.Rings q.flit (part F (l.obj b)).h (v a)) :
    ∀ z, p.Echo q (part F z).h := by
  have p1 : seq.Realizes (P.Pres j) j (F.comp p.a) :=
    seq.realizes_pointwise fun z =>
      plays bp bq (b z) (fun x => (part F z).h.mapIso (p.like x))
  have p2 : seq.Realizes (P.Pres j) j ((q.a.post Z.bar).comp F) :=
    seq.realizes_pointwise fun z =>
      plays bp bq (b z) (fun x => q.like ((part F z).ob x))
  exact (backBeat c up p1 p2
    (Buzz.two (F := F) (p := p) (q := q) (r ⋙ j.h) l hot cr n h)).elim
      (fun e k => Buzz.hear_part e k)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
