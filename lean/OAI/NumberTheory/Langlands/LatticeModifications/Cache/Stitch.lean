module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sharp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sheet

/-!
# Recognition from a patch

Given a keen source and clear target panel, matching patches between
sheets lift to isomorphism of enhanced nicks if the first sheet is fat.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stitch
open _root_.CategoryTheory Filter DG

variable {T : Type} [SmallCategory T]
variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
variable {G : Graph} {R W Z : DGCat.{0}}
variable {g : G.Rep R.Obj} {p : T ⥤ W.Obj ⥤ Z.Obj}

variable {l : Filter T} {s : Scanner Z} (c : Clear p l) (d : s.Good)

attribute [local irreducible] DGCat.instCategoryObj

def Oiled (p : T ⥤ W.Obj ⥤ Z.Obj) (s : Scanner Z) (X : W.Obj) (x : T) : Prop :=
  s.Warm ((p.obj x).obj X)

abbrev RichAt (p : T ⥤ W.Obj ⥤ Z.Obj) (s : Scanner Z) (Ω : M)
    (r : Row M W.Obj) (x : T) : Prop :=
  s.Fat Ω (r.map (p.obj x))

include c d

lemma noNeg {X Y} (u : ∀ᶠ x in l, Oiled p s X x) (v : ∀ᶠ x in l, Oiled p s Y x) :
    W.NoNeg X Y :=
  (c _ (u.and v) X Y (fun _ _ h k => d.noNeg h.1 k.2)).1

variable {r q : Row M W.Obj}

lemma sharp {cut : T → Prop} (hi : ∀ᶠ x in l, cut x)
    (u : ∀ x, cut x → RichAt p s Ω r x) (v : ∀ x, cut x → RichAt p s Ω q x) :
    Sharp (sharpen M (optics p)) cut r q :=
  sharp_row (Row.both_two (p := fun X => ∀ x, cut x → Oiled p s X x)
    (r := r) (q := q)
    ⟨fun _ h => (u _ h).warm.1, fun _ h => (u _ h).warm.2⟩
    ⟨fun _ h => (v _ h).warm.1, fun _ h => (v _ h).warm.2⟩
    (fun X Y a b => (c cut hi X Y (fun _ _ h k => d.noNeg (a _ h) (b _ k))).2))


lemma ext (u : ∀ᶠ x in l, RichAt p s Ω r x) (v : ∀ᶠ x in l, RichAt p s Ω q x)
    (f h : r ⟶ q)
    (e : ∀ᶠ x in l, (p.obj x).map f.src = (p.obj x).map h.src) :
    f = h := by
  apply (sharp c d (u.and (v.and e)) (fun _ i => i.1) (fun _ i => i.2.1)).ext
  intro x i
  exact d.row_ext i.1 i.2.1.warm.2 (Row.mapHom f _) (Row.mapHom h _) i.2.2

lemma lift (u : ∀ᶠ x in l, RichAt p s Ω r x)
    {cut : T → Prop} (hi : ∀ᶠ x in l, cut x)
    (e : ∀ x, cut x → (r.map (p.obj x) ≅ q.map (p.obj x)))
    (n : ∀ {x y} (f : x ⟶ y) h k,
      (p.map f).app r.src ≫ (e y k).hom.src = (e x h).hom.src ≫ (p.map f).app q.src) :
    ∃ i : r ≅ q, ∀ᶠ x in l, ∀ h, (p.obj x).map i.hom.src = (e x h).hom.src := by
  let ok := fun x => RichAt p s Ω r x ∧ cut x
  have top : ∀ᶠ x in l, ok x := u.and hi
  have a : ∀ x, ok x → RichAt p s Ω r x := fun _ h => h.1
  have b : ∀ x, ok x → RichAt p s Ω q x := fun _ h => h.1.iso (e _ h.2)

  obtain ⟨i,t⟩ := (sharp c d top a a).iso (sharp c d top a b) (sharp c d top b a)
    (sharp c d top b b) (fun x h => e x h.2) (fun f h k =>
      d.row_ext (a _ h) (b _ k).warm.2 _ _ (n f h.2 k.2))
  exact ⟨i, top.mono fun x h _ => congrArg Row.Hom.src (t x h)⟩

variable {a b : Nick M R W}

lemma atGraph (k : Keen g W)
    (u : (a.sheet g p).Fat Ω s l) (v : (b.sheet g p).Fat Ω s l) :
    Sharp (sharpen M (tips g W)) (fun _ => True) a b := by
  let ok := fun F : Enh R W => ∀ i, ∀ᶠ x in l, Oiled p s (F.ob (g.obj i)) x
  apply sharp_row
  exact Row.both_two (p := ok) (r := a) (q := b)
    ⟨fun i => (u i).mono fun _ h => h.warm.1, fun i => (u i).mono fun _ h => h.warm.2⟩
    ⟨fun i => (v i).mono fun _ h => h.warm.1, fun i => (v i).mono fun _ h => h.warm.2⟩
    (fun F H α β => k F H (fun i j => noNeg c d (α i) (β j)))


theorem recognize (k : Keen g W) (u : (a.sheet g p).Fat Ω s l)
    (h : (a.sheet g p).Match (b.sheet g p) l) : Nonempty (a ≅ b) := by
  obtain ⟨e⟩ := h
  have v : (b.sheet g p).Fat Ω s l := by
    intro i
    filter_upwards [u i, e.high i] with x hi ok
    exact hi.iso (e.iso i x ok)
  choose t dt using fun i => lift c d (r := a.eval (g.obj i)) (q := b.eval (g.obj i))
    (u i) (e.high i) (e.iso i) (e.thread i)
  have n {i j} (f : G.edge i j) :
      a.evalMap (g.map f) ≫ (t j).hom = (t i).hom ≫ b.evalMap (g.map f) := by
    refine ext c d (u i) (v j) _ _ ?_
    filter_upwards [dt i, dt j, e.wire f, e.high i, e.high j] with x hi hj w oi oj
    rw [Row.comp_src, Row.comp_src, Functor.map_comp, Functor.map_comp, hi oi, hj oj]
    exact w oi oj
  obtain ⟨i,_⟩ := (atGraph c d k u u).iso (atGraph c d k u v) (atGraph c d k v u)
    (atGraph c d k v v) (fun i _ => t i) (fun f _ _ => n f)
  exact ⟨i⟩


theorem diagnose {X : DGCat.{0}} {b : Nick M X W} (k : Keen g W)
    (j : Enh R X) {f : G.Rep X.Obj} (q : Nonempty (g.post j.h ≅ f))
    (u : (a.sheet g p).Fat Ω s l) (h : (a.sheet g p).Match (b.sheet f p) l) :
    Nonempty (a ≅ b.pre j) := by
  apply recognize c d k u
  rw [Nick.sheet_pre]
  exact h.trans ((b.sheet_rep p q.some.symm).match l)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stitch
