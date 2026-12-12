module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-! # Triangle pairs

Some notational shortcuts and elementary consequences of triangulation.
We use `TPair` (a pair of composable arrows extending to a distinguished
triangle) to simplify sign/shift handling: all four-term exactness arguments
can be stated with two such pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject
open Pretriangulated Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {X Y Z X' Y' Z' W : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- Consecutive first and second arrows of some distinguished triangle. -/
def TPair (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ d : Z ⟶ X⟦(1:ℤ)⟧, Triangle.mk f g d ∈ distTriang C

/-- The vertices. -/
def TVert (X Y Z : C) : Prop := ∃ (f : X ⟶ Y) (g : Y ⟶ Z), TPair f g

theorem TPair.vert (h : TPair f g) : TVert X Y Z := ⟨_, _, h⟩

theorem tcone (f : X ⟶ Y) : ∃ (Z : C) (g : Y ⟶ Z), TPair f g :=
  distinguished_cocone_triangle f

theorem tfiber (g : Y ⟶ Z) : ∃ (X : C) (f : X ⟶ Y), TPair f g :=
  distinguished_cocone_triangle₁ g

theorem tmiddle (d : Z ⟶ X⟦(1:ℤ)⟧) :
    ∃ (Y : C) (f : X ⟶ Y) (g : Y ⟶ Z), TPair f g ∧ TPair g d := by
  obtain ⟨Y, f, g, t⟩ := distinguished_cocone_triangle₂ d
  exact ⟨Y, f, g, ⟨d, t⟩, _, rot_of_distTriang _ t⟩

namespace TPair

theorem of_mem {d : Z ⟶ X⟦(1:ℤ)⟧} (h : Triangle.mk f g d ∈ distTriang C) : TPair f g :=
  ⟨_, h⟩

theorem left (p : TPair f g) : ∃ d : Z⟦(-1:ℤ)⟧ ⟶ X, TPair d f :=
  ⟨_, _, inv_rot_of_distTriang _ p.choose_spec⟩

theorem right (p : TPair f g) : ∃ d : Z ⟶ X⟦(1:ℤ)⟧, TPair g d :=
  ⟨_, _, rot_of_distTriang _ p.choose_spec⟩

theorem zero (p : TPair f g) : f ≫ g = 0 :=
  comp_distTriang_mor_zero₁₂ _ p.choose_spec

theorem lift (p : TPair f g) {u : W ⟶ Y} (h : u ≫ g = 0) : ∃ v, u = v ≫ f :=
  Triangle.coyoneda_exact₂ _ p.choose_spec u h

theorem desc (p : TPair f g) {u : Y ⟶ W} (h : f ≫ u = 0) : ∃ v, u = g ≫ v :=
  Triangle.yoneda_exact₂ _ p.choose_spec u h

theorem iso_f (p : TPair f g) : IsIso f ↔ IsZero Z :=
  (Triangle.isZero₃_iff_isIso₁ _ p.choose_spec).symm

theorem iso_g (p : TPair f g) : IsIso g ↔ IsZero X :=
  (Triangle.isZero₁_iff_isIso₂ _ p.choose_spec).symm

theorem isZero (p : TPair f g) (x : IsZero X) (z : IsZero Z) : IsZero Y :=
  Triangle.isZero₂_of_isZero₁₃ _ p.choose_spec x z

theorem of_iso_f (z : IsZero Z) (e : IsIso f) : TPair f g :=
  ⟨0, (Triangle.distinguished_iff_of_isZero₃ _ z).2 e⟩

theorem of_iso_g (x : IsZero X) (e : IsIso g) : TPair f g :=
  ⟨0, (Triangle.distinguished_iff_of_isZero₁ _ x).2 e⟩

theorem zero_middle (y : IsZero Y) (e : Z ≅ X⟦(1:ℤ)⟧) : TPair f g :=
  ⟨e.hom, (Triangle.distinguished_iff_of_isZero₂ _ y).2 (Iso.isIso_hom e)⟩

theorem susp (X : C) : TPair (0 : X ⟶ 0) (0 : _ ⟶ X⟦(1:ℤ)⟧) :=
  ⟨_, contractible_distinguished₂ X⟩

end TPair

namespace TVert

theorem zero_right (z : IsZero Z) (e : X ≅ Y) : TVert X Y Z :=
  ⟨e.hom, 0, .of_iso_f z inferInstance⟩

theorem zero_left (x : IsZero X) (e : Y ≅ Z) : TVert X Y Z :=
  ⟨0, e.hom, .of_iso_g x inferInstance⟩

theorem iso_f (t : TVert X Y Z) (z : IsZero Z) : Nonempty (X ≅ Y) := by
  obtain ⟨f,g,h⟩ := t
  have := h.iso_f.mpr z
  exact ⟨asIso f⟩

theorem iso_g (t : TVert X Y Z) (x : IsZero X) : Nonempty (Y ≅ Z) := by
  obtain ⟨f,g,h⟩ := t
  have := h.iso_g.mpr x
  exact ⟨asIso g⟩

theorem iso_susp (t : TVert X Y Z) (y : IsZero Y) : Nonempty (Z ≅ X⟦(1:ℤ)⟧) := by
  obtain ⟨f,g,h⟩ := t
  obtain ⟨d, hd⟩ := h.right
  exact hd.vert.iso_g y

theorem left (t : TVert X Y Z) : TVert (Z⟦(-1:ℤ)⟧) X Y := by
  obtain ⟨f,g,h⟩ := t
  exact h.left.choose_spec.vert

theorem right (t : TVert X Y Z) : TVert Y Z (X⟦(1:ℤ)⟧) := by
  obtain ⟨f,g,h⟩ := t
  exact h.right.choose_spec.vert

end TVert

theorem TPair.cone_iso (t : TPair f g) (t' : TPair f' g') (i : X ≅ X') (j : Y ≅ Y')
    (s : f ≫ j.hom = i.hom ≫ f') : Nonempty (Z ≅ Z') :=
  ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ t.choose_spec t'.choose_spec i j s)⟩

theorem TPair.fiber_iso (t : TPair f g) (t' : TPair f' g') (i : Y ≅ Y') (j : Z ≅ Z')
    (s : g ≫ j.hom = i.hom ≫ g') : Nonempty (X ≅ X') := by
  obtain ⟨e⟩ := t.right.choose_spec.cone_iso t'.right.choose_spec i j s
  exact ⟨(shiftFunctor C 1).preimageIso e⟩

theorem TPair.transport (t : TPair f g) (i : X ≅ X') (j : Y ≅ Y') (k : Z ≅ Z')
    (s : f ≫ j.hom = i.hom ≫ f') (r : g ≫ k.hom = j.hom ≫ g') : TPair f' g' := by
  obtain ⟨d,t⟩ := t
  refine ⟨k.inv ≫ d ≫ i.hom⟦(1:ℤ)⟧', isomorphic_distinguished _ t _
    (Triangle.isoMk _ _ i j k s r ?_).symm⟩
  change d ≫ _ = k.hom ≫ k.inv ≫ d ≫ _
  rw [Iso.hom_inv_id_assoc]

theorem TVert.transport (t : TVert X Y Z) (i : X ≅ X') (j : Y ≅ Y') (k : Z ≅ Z') :
    TVert X' Y' Z' := by
  obtain ⟨f,g,t⟩ := t
  exact ⟨i.inv ≫ f ≫ j.hom, j.inv ≫ g ≫ k.hom, t.transport i j k
    (by rw [Iso.hom_inv_id_assoc]) (by rw [Iso.hom_inv_id_assoc])⟩

theorem tsumPair (X Z : C) : TPair (biprod.inl : X ⟶ X ⊞ Z) biprod.snd :=
  ⟨_, binaryBiproductTriangle_distinguished X Z⟩

theorem TVert.sum (X Z : C) : TVert X (X ⊞ Z) Z := (tsumPair X Z).vert

theorem TVert.iso_split (t : TVert X Y Z) (e : ∀ d : Z ⟶ X⟦(1:ℤ)⟧, d = 0) :
    Nonempty (Y ≅ X ⊞ Z) := by
  obtain ⟨_, _, d, t⟩ := t
  exact ⟨(exists_iso_binaryBiproduct_of_distTriang _ t (e d)).choose⟩

theorem TVert.swap (t : TVert X Y Z) (e : ∀ d : Z ⟶ X⟦(1:ℤ)⟧, d = 0) : TVert Z Y X := by
  obtain ⟨i⟩ := t.iso_split e
  exact (sum Z X).transport (Iso.refl _) (biprod.braiding Z X ≪≫ i.symm) (Iso.refl _)

section Oct

variable [IsTriangulated C] {U : C}

theorem oct_cone {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    {a₂ : Y ⟶ X'} {b₂ : Z ⟶ Y'} {c₂ : Z ⟶ Z'}
    (s : a ≫ b = c) (ta : TPair a a₂) (tb : TPair b b₂) (tc : TPair c c₂) :
    TVert X' Z' Y' :=
  (TPair.of_mem (someOctahedron s ta.choose_spec tb.choose_spec tc.choose_spec).mem).vert

theorem oct_fiber {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    {a₁ : X' ⟶ X} {b₁ : Y' ⟶ Y} {c₁ : Z' ⟶ X}
    (s : a ≫ b = c) (ta : TPair a₁ a) (tb : TPair b₁ b) (tc : TPair c₁ c) :
    TVert X' Z' Y' :=
  (TPair.of_mem (someOctahedron' s ta.choose_spec tb.choose_spec tc.choose_spec).mem).vert

/-- Reparenthesize (XY)Z into X(YZ). -/
theorem assocTVert (a : TVert X W Y) (b : TVert W U Z) :
    ∃ V, TVert X U V ∧ TVert Y V Z := by
  obtain ⟨i,_,a⟩ := a
  obtain ⟨j,_,b⟩ := b
  obtain ⟨_,_,c⟩ := tcone (i ≫ j)
  exact ⟨_, c.vert, oct_cone rfl a b c⟩

/-- Reparenthesize X(YZ) into (XY)Z. -/
theorem reassocTVert (a : TVert X U W) (b : TVert Y W Z) :
    ∃ V, TVert X V Y ∧ TVert V U Z := by
  obtain ⟨_,i,a⟩ := a
  obtain ⟨_,j,b⟩ := b
  obtain ⟨_,_,c⟩ := tfiber (i ≫ j)
  exact ⟨_, oct_fiber rfl a b c, c.vert⟩

end Oct

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Minimal exactness condition; weaker structure than triangulated functor. -/
def Pairs (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, TPair f g → TPair (F.map f) (F.map g)

theorem triangulated_pairs (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : Pairs F :=
  fun _ _ _ _ _ h => ⟨_, F.map_distinguished _ h.choose_spec⟩

theorem TPair.neg_neg (h : TPair f g) : TPair (-f) (-g) :=
  h.transport (Iso.refl _) (-(Iso.refl _)) (Iso.refl _) (by simp) (by simp)

theorem shift_pairs (n : ℤ) : Pairs (shiftFunctor C n) := by
  intro X Y Z f g h
  have s : TPair (n.negOnePow • f⟦n⟧') (n.negOnePow • g⟦n⟧') :=
    ⟨_, Triangle.shift_distinguished _ h.choose_spec n⟩
  rcases Int.units_eq_one_or n.negOnePow with e | e
  · simpa [e] using s
  · simpa [e] using s.neg_neg

theorem TVert.map (t : TVert X Y Z) {F : C ⥤ D} (hF : Pairs F) :
    TVert (F.obj X) (F.obj Y) (F.obj Z) := by
  obtain ⟨_,_,h⟩ := t
  exact (hF h).vert

theorem TVert.shift (t : TVert X Y Z) (n : ℤ) :
    TVert (X⟦n⟧) (Y⟦n⟧) (Z⟦n⟧) :=
  t.map (shift_pairs n)

theorem Pairs.map_isZero {F : C ⥤ D} (hF : Pairs F) (h : IsZero X) : IsZero (F.obj X) := by
  have t : TPair (𝟙 X) (𝟙 X) := .of_iso_f h inferInstance
  exact (hF t).iso_f.mp inferInstance

theorem Pairs.iso_susp {F : C ⥤ D} (hF : Pairs F) (X : C) :
    Nonempty (F.obj (X⟦(1:ℤ)⟧) ≅ (F.obj X)⟦(1:ℤ)⟧) :=
  ((TPair.susp X).vert.map hF).iso_susp (hF.map_isZero (isZero_zero C))

/-! ## Extension closure, with an optional constraint on the generators used -/

variable {I : Type*}

/-- Extension closure of `T i` for `P i`. -/
inductive Filt (T : I → C) (P : I → Prop) : C → Prop
  | zero {X : C} (h : IsZero X) : Filt T P X
  | line (i : I) (p : P i) : Filt T P (T i)
  | ext {X Y Z : C} (t : TVert X Y Z) (x : Filt T P X) (z : Filt T P Z) : Filt T P Y

/-- Extension closure, all indices. -/
abbrev Heart (T : I → C) : C → Prop := Filt T fun _ => True

variable {T : I → C} {P Q : I → Prop} {J : Type*} {R : J → Prop}

namespace Filt

theorem iso (x : Filt T P X) (e : X ≅ Y) : Filt T P Y :=
  .ext (.zero_right (isZero_zero C) e) x (.zero (isZero_zero C))

theorem sum (x : Filt T P X) (z : Filt T P Z) : Filt T P (X ⊞ Z) :=
  .ext (.sum X Z) x z

theorem include_of {S : J → C} (x : Filt T P X)
    (h : ∀ i, P i → Filt S R (T i)) : Filt S R X := by
  induction x with
  | zero e => exact .zero e
  | line i p => exact h i p
  | ext t _ _ a b => exact .ext t a b

theorem mono (x : Filt T P X) (h : ∀ i, P i → Q i) : Filt T Q X :=
  x.include_of fun i p => .line _ (h i p)

theorem heart (x : Filt T P X) : Heart T X :=
  x.mono fun _ _ => trivial

theorem map {F : C ⥤ D} {S : J → D} (x : Filt T P X) (hF : Pairs F)
    (h : ∀ i, P i → Filt S R (F.obj (T i))) : Filt S R (F.obj X) := by
  induction x with
  | zero e => exact .zero (hF.map_isZero e)
  | line i p => exact h i p
  | ext t _ _ a b => exact .ext (t.map hF) a b

theorem isZero (x : Filt T P X) (h : ∀ i, P i → IsZero (T i)) : IsZero X := by
  induction x with
  | zero e => exact e
  | line i p => exact h i p
  | ext t _ _ a b =>
    obtain ⟨_,_,s⟩ := t
    exact s.isZero a b

/-- Devissage with top quotient a line. -/
@[elab_as_elim]
theorem topInduction [IsTriangulated C]
    {motive : (X : C) → Filt T P X → Prop} {Y : C} (hy : Filt T P Y)
    (zero : ∀ {X : C} (h : IsZero X), motive X (.zero h))
    (step : ∀ (i : I) (p : P i) {X Y : C} (t : TVert X Y (T i)) (x : Filt T P X),
      motive X x → motive Y (.ext t x (.line i p))) : motive Y hy := by
  let M (A : C) (a : Filt T P A) :=
    ∀ {B} (e : A ≅ B), motive B (a.iso e)
  have cps : ∀ {Z} (z : Filt T P Z) {X Y : C} (t : TVert X Y Z) (x : Filt T P X),
      M X x → M Y (.ext t x z) := by
    intro Z z
    induction z with
    | zero h =>
      intro _ _ t _ m _ e
      exact m ((t.iso_f h).some ≪≫ e)
    | line i p =>
      intro _ _ t x m _ e
      exact step i p (t.transport (Iso.refl _) e (Iso.refl _)) x (m (Iso.refl _))
    | ext u a b ha hb =>
      intro _ _ t x m
      obtain ⟨_, r, s⟩ := reassocTVert t u
      exact hb s (.ext r x a) (ha r x m)
  have e := isZero_zero C
  exact cps hy (.zero_left e (Iso.refl _)) (.zero e)
    (fun f => zero (e.of_iso f.symm)) (Iso.refl _)

/-- Devissage with bottom constituent a line. -/
@[elab_as_elim]
theorem botInduction [IsTriangulated C]
    {motive : (X : C) → Filt T P X → Prop} {Y : C} (hy : Filt T P Y)
    (zero : ∀ {X : C} (h : IsZero X), motive X (.zero h))
    (step : ∀ (i : I) (p : P i) {X Y : C} (t : TVert (T i) Y X) (x : Filt T P X),
      motive X x → motive Y (.ext t (.line i p) x)) : motive Y hy := by
  let M (A : C) (a : Filt T P A) :=
    ∀ {B} (e : A ≅ B), motive B (a.iso e)
  have cps : ∀ {Z} (z : Filt T P Z) {X Y : C} (t : TVert Z Y X) (x : Filt T P X),
      M X x → M Y (.ext t z x) := by
    intro Z z
    induction z with
    | zero h =>
      intro _ _ t _ m _ e
      exact m ((t.iso_g h).some.symm ≪≫ e)
    | line i p =>
      intro _ _ t x m _ e
      exact step i p (t.transport (Iso.refl _) e (Iso.refl _)) x (m (Iso.refl _))
    | ext u a b ha hb =>
      intro _ _ t x m
      obtain ⟨_, s, r⟩ := assocTVert u t
      exact ha s (.ext r b x) (hb r x m)
  have e := isZero_zero C
  exact cps hy (.zero_right e (Iso.refl _)) (.zero e)
    (fun f => zero (e.of_iso f.symm)) (Iso.refl _)

theorem top [IsTriangulated C] (y : Filt T P Y) :
    IsZero Y ∨ ∃ i, P i ∧ ∃ X, TVert X Y (T i) ∧ Filt T P X := by
  induction y using topInduction with
  | zero e => exact .inl e
  | step i p t x => exact .inr ⟨i,p,_,t,x⟩

theorem bot [IsTriangulated C] (y : Filt T P Y) :
    IsZero Y ∨ ∃ i, P i ∧ ∃ X, TVert (T i) Y X ∧ Filt T P X := by
  induction y using botInduction with
  | zero e => exact .inl e
  | step i p t x => exact .inr ⟨i,p,_,t,x⟩

end Filt

/-! ## Vanishing and sorting -/

/-- Convenient notation for vanishing Homs. -/
def Vanish {C : Type*} [Category* C] [HasZeroMorphisms C] (X Y : C) : Prop :=
  ∀ f : X ⟶ Y, f = 0

theorem TVert.vanish_to (t : TVert X Y Z)
    (x : Vanish W X) (z : Vanish W Z) : Vanish W Y := by
  obtain ⟨i,p,t⟩ := t
  intro f
  obtain ⟨v,rfl⟩ := t.lift (z (f ≫ p))
  rw [x v, zero_comp]

theorem TVert.vanish_from (t : TVert X Y Z)
    (x : Vanish X W) (z : Vanish Z W) : Vanish Y W := by
  obtain ⟨i,p,t⟩ := t
  intro f
  obtain ⟨v,rfl⟩ := t.desc (x (i ≫ f))
  rw [z v, comp_zero]

namespace Filt

theorem vanish_to (x : Filt T P X)
    (h : ∀ i, P i → Vanish W (T i)) : Vanish W X := by
  induction x with
  | zero e => exact fun _ => e.eq_of_tgt _ _
  | line i p => exact h i p
  | ext t _ _ a b => exact t.vanish_to a b

theorem vanish_from (x : Filt T P X)
    (h : ∀ i, P i → Vanish (T i) W) : Vanish X W := by
  induction x with
  | zero e => exact fun _ => e.eq_of_src _ _
  | line i p => exact h i p
  | ext t _ _ a b => exact t.vanish_from a b

theorem shift (x : Filt T P X) (n : ℤ) : Filt (fun i => (T i)⟦n⟧) P (X⟦n⟧) :=
  x.map (shift_pairs n) fun i p => .line i p

theorem vanish_shift {S : J → C} (x : Filt T P X) (y : Filt S R Y) (n : ℤ)
    (h : ∀ i, P i → ∀ j, R j → Vanish (T i) ((S j)⟦n⟧)) :
    Vanish X (Y⟦n⟧) :=
  x.vanish_from fun i p => (y.shift n).vanish_to (h i p)

variable [IsTriangulated C] {L H : I → Prop}

private theorem swapOne {j : I}
    (swap : ∀ i, H i → ∀ {B}, TVert (T i) B (T j) → TVert (T j) B (T i) ∨ IsZero B)
    (lj : L j) (x : Filt T H X) (t : TVert X Y (T j)) :
    ∃ A B, TVert A Y B ∧ Filt T L A ∧ Filt T H B := by
  induction x using topInduction generalizing Y with
  | zero e =>
    obtain ⟨i⟩ := t.iso_g e
    exact ⟨_, _, .zero_right e i.symm, .line j lj, .zero e⟩
  | step i p s u ih =>
    obtain ⟨B, a, b⟩ := assocTVert s t
    rcases swap i p b with c|e
    · obtain ⟨_, d, e⟩ := reassocTVert a c
      obtain ⟨_, _, f, g, h⟩ := ih d
      obtain ⟨_, v, w⟩ := assocTVert f e
      exact ⟨_, _, v, g, .ext w h (.line _ p)⟩
    · obtain ⟨k⟩ := a.iso_f e
      exact ⟨_, _, .zero_left e k.symm, .zero e, u⟩

/-- If generators can be pairwise swapped into L then H order (allow
also cancellation), one can sort extension towers. -/
theorem sort (x : Filt T P X) (cover : ∀ i, P i → L i ∨ H i)
    (swap : ∀ i, H i → ∀ j, L j →
      ∀ {B}, TVert (T i) B (T j) → TVert (T j) B (T i) ∨ IsZero B) :
    ∃ A B, TVert A X B ∧ Filt T L A ∧ Filt T H B := by
  induction x using topInduction with
  | zero e => exact ⟨_, _, .zero_right e (Iso.refl _), .zero e, .zero e⟩
  | step j p t _ ih =>
    obtain ⟨_, _, s, l, h⟩ := ih
    obtain ⟨_, a, b⟩ := assocTVert s t
    rcases cover j p with q|q
    · obtain ⟨_, _, c, d, e⟩ := swapOne (fun i r => swap i r j q) q h b
      obtain ⟨_, v, w⟩ := reassocTVert a c
      exact ⟨_, _, w, .ext v l d, e⟩
    · exact ⟨_, _, a, l, .ext b h (.line _ q)⟩

theorem sort_of_vanish (x : Filt T P X) (cover : ∀ i, P i → L i ∨ H i)
    (v : ∀ i, H i → ∀ j, L j → Vanish (T j) ((T i)⟦(1:ℤ)⟧)) :
    ∃ A B, TVert A X B ∧ Filt T L A ∧ Filt T H B :=
  x.sort cover fun i hi j lj _ t => .inl (t.swap (v i hi j lj))

end Filt

/-! ## Devissage of bijectivity on Hom -/

section Cancel

variable {F : C ⥤ D}

open Function

private theorem bijective_target_basic [F.Additive]
    (hF : Pairs F) (t : TPair f g)
    (x : Bijective (F.map (X := W) (Y := X)))
    (z : Bijective (F.map (X := W) (Y := Z)))
    (x' : Injective (F.map (X := W) (Y := X⟦(1:ℤ)⟧)))
    (z' : Surjective (F.map (X := W) (Y := Z⟦(-1:ℤ)⟧))) :
    Bijective (F.map (X := W) (Y := Y)) := by
  constructor
  · intro u v h
    have h₀ : F.map (u-v) = 0 := by rw [F.map_sub, h, sub_self]
    apply sub_eq_zero.mp
    obtain ⟨w, e⟩ := t.lift (u := u-v) (z.1 (by rw [F.map_comp, h₀, zero_comp, F.map_zero]))
    obtain ⟨d, s⟩ := t.left
    rw [e, F.map_comp] at h₀
    obtain ⟨y, r⟩ := (hF s).lift h₀
    obtain ⟨k, rfl⟩ := z' y
    rw [← F.map_comp] at r
    rw [e, x.1 r, assoc, s.zero, comp_zero]
  · intro u
    obtain ⟨v,h⟩ := z.2 (u ≫ F.map g)
    obtain ⟨d,s⟩ := t.right
    have : v ≫ d = 0 := x' (by rw [F.map_comp, h, assoc, (hF s).zero, comp_zero, F.map_zero])
    obtain ⟨w,rfl⟩ := s.lift this
    rw [F.map_comp] at h
    obtain ⟨y,r⟩ := (hF t).lift (u := u - F.map w) (by rw [sub_comp, h, sub_self])
    obtain ⟨k,rfl⟩ := x.2 y
    exact ⟨k ≫ f + w, by rw [F.map_add, F.map_comp, ← r, sub_add_cancel]⟩

omit [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] in
theorem bijective_target_iso
    (x : Bijective (F.map (X := W) (Y := X))) (e : X ≅ Y) :
    Bijective (F.map (X := W) (Y := Y)) := by
  constructor
  · intro a b h
    rw [← cancel_mono e.inv]
    exact x.1 (by rw [F.map_comp, F.map_comp, h])
  · intro u
    obtain ⟨v,h⟩ := x.2 (u ≫ F.map e.inv)
    exact ⟨v ≫ e.hom, by rw [F.map_comp, h, assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.comp_id]⟩

theorem Filt.bijective_target [F.Additive] (x : Filt T P X) (hF : Pairs F)
    (one : ∀ i, P i → ∀ n : ℤ, Bijective (F.map (X := W) (Y := (T i)⟦n⟧))) (n : ℤ) :
    Bijective (F.map (X := W) (Y := X⟦n⟧)) := by
  induction x generalizing n with
  | zero e =>
    have e' := (shift_pairs n).map_isZero e
    exact ⟨fun _ _ _ => e'.eq_of_tgt _ _, fun _ => ⟨0, (hF.map_isZero e').eq_of_tgt _ _⟩⟩
  | line i p => exact one i p n
  | ext t _ _ a b =>
    obtain ⟨_,_,s⟩ := t.shift n
    exact bijective_target_basic hF s (a n) (b n)
      (bijective_target_iso (a (n+1)) ((shiftFunctorAdd C n 1).app _)).1
      (bijective_target_iso (b (n+ -1)) ((shiftFunctorAdd C n (-1)).app _)).2

theorem Pairs.middle {U V N : D} (hF : Pairs F) (t : TVert U V N)
    (x : F.obj X ≅ U) (z : F.obj Z ≅ N)
    (surj : Surjective (F.map (X := Z) (Y := X⟦(1:ℤ)⟧))) :
    ∃ Y, TVert X Y Z ∧ Nonempty (F.obj Y ≅ V) := by
  obtain ⟨e⟩ := hF.iso_susp X
  obtain ⟨_, _, s⟩ :=
    (t.transport x.symm (Iso.refl _) z.symm).right.transport
      (Iso.refl _) (Iso.refl _) e.symm
  rename_i a b
  obtain ⟨d,rfl⟩ := surj b
  obtain ⟨Y,_,_,r,u⟩ := tmiddle d
  exact ⟨Y, r.vert, (hF u).fiber_iso s (Iso.refl _) (Iso.refl _) (by simp)⟩

/-- If fully faithful on shifts against generators, then the generated target
is essentially in the image. -/
theorem Filt.descend [F.Additive] [IsTriangulated D] {S : J → D} {U : D}
    (u : Filt S R U) (hF : Pairs F)
    (gen : ∀ j, R j → ∃ i, P i ∧ Nonempty (F.obj (T i) ≅ S j))
    (ff : ∀ i, P i → ∀ k, P k → ∀ n : ℤ, Bijective (F.map (X := T i) (Y := (T k)⟦n⟧))) :
    ∃ X, Filt T P X ∧ Nonempty (F.obj X ≅ U) := by
  induction u using Filt.topInduction with
  | zero e =>
    have z := isZero_zero C
    exact ⟨_, .zero z, ⟨(hF.map_isZero z).iso e⟩⟩
  | step j r t _ ih =>
    obtain ⟨_, x, ⟨e⟩⟩ := ih
    obtain ⟨i, p, ⟨g⟩⟩ := gen j r
    obtain ⟨Y,s,h⟩ := hF.middle t e g (x.bijective_target hF (ff i p) 1).2
    exact ⟨Y, .ext s x (.line _ p), h⟩

end Cancel
end OAI.NumberTheory.Transcendence.MixedTate.MT
