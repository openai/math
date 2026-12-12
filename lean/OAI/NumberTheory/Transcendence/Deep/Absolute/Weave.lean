module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Functional
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PP
public import OAI.NumberTheory.Transcendence.Deep.Et.Cup

/-! Packaging for verifying a natural and multiplicative comparison via zigzags.

`Fam p`: the groups for each cell, cohomology degree and filtration length.
`Ops`: the operations we want to preserve, namely product, restriction
(for simultaneous decrease of filtration length and morphism along Galois)
and degree shift.
`Good`: a relation defining a function, additive and preserving operations.
`Morph`: operations are preserved (for an explicit additive map).

Use `Good.comp` to chain, `Good.fraction` when inverting p is needed.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Deep.Weave

open Arith.Local AlgebraicGeometry

abbrev Sch (p : ℕ) [Fact p.Prime] := SchFT (Qpbar p)
abbrev Fam (p : ℕ) [Fact p.Prime] := ℕ → Cell (Sch p) → ℤ → AddCommGrpCat.{1}

variable {p : ℕ} [Fact p.Prime]

abbrev Fam.Rel (A B : Fam p) :=
  ∀ (L : ℕ) (X : Cell (Sch p)) (i : ℤ), A L X i → B L X i → Prop

abbrev Fam.Map (A B : Fam p) :=
  ∀ (L : ℕ) (X : Cell (Sch p)) (i : ℤ), A L X i →+ B L X i

structure Ops (A : Fam p) where
  res {L K : ℕ} {X Y : Cell (Sch p)} {i : ℤ}
    (h : (K : ℕ∞) ≤ L) (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom)) :
    A L Y i →+ A K X i
  shift {L : ℕ} {X : Cell (Sch p)} {s j i : ℤ} (h : s+j=i) :
    A L (X.shift s) i →+ A L X j
  cross {L : ℕ} {X Y : Cell (Sch p)} {i j k : ℤ} (h : i+j=k) :
    A L X i →+ A L Y j →+ A L (X ⊗ Y) k

variable {A B C : Fam p} {a : Ops A} {b : Ops B} {c : Ops C}

structure Good (a : Ops A) (b : Ops B) (R : A.Rel B) : Prop where
  func (L X i) : Functional (R L X i)
  res {L K : ℕ} {X Y : Cell (Sch p)} {i : ℤ}
    (h : (K : ℕ∞) ≤ L) (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom)) {x y} :
    R L Y i x y → R K X i (a.res h g f x) (b.res h g f y)
  shift {L : ℕ} {X : Cell (Sch p)} {s j i : ℤ} (h : s+j=i) {x y} :
    R L (X.shift s) i x y → R L X j (a.shift h x) (b.shift h y)
  cross {L : ℕ} {X Y : Cell (Sch p)} {i j k : ℤ} (h : i+j=k) {x y x' y'} :
    R L X i x y → R L Y j x' y' → R L _ k (a.cross h x x') (b.cross h y y')

structure Morph (a : Ops A) (b : Ops B) (u : A.Map B) : Prop where
  res {L K : ℕ} {X Y : Cell (Sch p)} {i : ℤ}
    (h : (K : ℕ∞) ≤ L) (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom)) (x) :
    u _ _ _ (a.res h g f x) = b.res h g f (u L Y i x)
  shift {L : ℕ} {X : Cell (Sch p)} {s j i : ℤ} (h : s+j=i) (x) :
    u _ _ _ (a.shift h x) = b.shift h (u L (X.shift s) i x)
  cross {L : ℕ} {X Y : Cell (Sch p)} {i j k : ℤ} (h : i+j=k) (x x') :
    u _ _ _ (a.cross h x x') = b.cross h (u L X i x) (u L Y j x')


variable {R : A.Rel B} {u : A.Map B}

lemma Good.comp {S : B.Rel C} (ha : Good a b R) (hb : Good b c S) :
    Good a c (fun L X i => Relation.Comp (R L X i) (S L X i)) where
  func L X i := (ha.func L X i).comp (hb.func L X i)
  res h g f _ _ := fun ⟨_, h₁, h₂⟩ => ⟨_, ha.res h g f h₁, hb.res h g f h₂⟩
  shift h _ _ := fun ⟨_, h₁, h₂⟩ => ⟨_, ha.shift h h₁, hb.shift h h₂⟩
  cross h _ _ _ _ := fun ⟨_, h₁, h₂⟩ ⟨_, k₁, k₂⟩ =>
    ⟨_, ha.cross h h₁ k₁, hb.cross h h₂ k₂⟩

lemma Morph.good (h : Morph a b u) :
    Good a b (fun L X i x y => u L X i x = y) where
  func _ _ _ := Functional.forward _
  res _ _ _ _ _ := by rintro rfl; exact h.res ..
  shift _ _ _ := by rintro rfl; exact h.shift ..
  cross _ _ _ _ _ := by rintro rfl rfl; exact h.cross ..

lemma Morph.inv (h : Morph a b u) (bij : ∀ L X i, Function.Bijective (u L X i)) :
    Good b a (fun L X i y x => u L X i x = y) where
  func _ _ _ := Functional.backward _ (bij ..)
  res _ _ _ _ _ := by rintro rfl; exact h.res ..
  shift _ _ _ := by rintro rfl; exact h.shift ..
  cross _ _ _ _ _ := by rintro rfl rfl; exact h.cross ..

lemma Good.pre {v : C.Map A} (h : Good a b R) (hv : Morph c a v) :
    Good c b (fun L X i x y => R L X i (v L X i x) y) where
  func L X i := (h.func L X i).pre _
  res _ _ _ _ _ := by rw [hv.res]; exact h.res _ _ _
  shift _ _ _ := by rw [hv.shift]; exact h.shift _
  cross _ _ _ _ _ := by rw [hv.cross]; exact h.cross _


lemma Good.fraction {v : A.Map C} (h : Good a b R) (hv : Morph a c v)
    (iso : ∀ L X i, NIso p (v L X i))
    (inv : ∀ L X i (n : ℕ), Function.Bijective fun y : B L X i => p ^ n • y) :
    Good c b (fun L X i => ViaFraction p (v L X i) (R L X i)) where
  func L X i := (h.func L X i).viaFraction (iso ..) (inv L X i)
  res e g f _ _ := ViaFraction.map _ _ _ (hv.res e g f) (fun _ _ t => h.res e g f t)
  shift e _ _ := ViaFraction.map _ _ _ (hv.shift e) (fun _ _ t => h.shift e t)
  cross e _ _ _ _ := ViaFraction.map₂ _ _ _ (hv.cross e) (fun _ _ _ _ t => h.cross e t)

/-- Relation by cospans indexed by n. Requires existence and uniqueness. -/
lemma Good.span {I : Type*} {C : I → Fam p} {c : ∀ j, Ops (C j)}
    {s : ∀ j, A.Map (C j)} {t : ∀ j, B.Map (C j)}
    (hs : ∀ j, Morph a (c j) (s j)) (ht : ∀ j, Morph b (c j) (t j))
    (ex : ∀ L X i x, ∃ y, ∀ j, s j L X i x = t j L X i y)
    (inj : ∀ L X i y y', (∀ j, t j L X i y = t j L X i y') → y = y') :
    Good a b (fun L X i x y => ∀ j, s j L X i x = t j L X i y) where
  func L X i := {
    «exists» := ex L X i
    unique h h' := inj L X i _ _ fun j => (h j).symm.trans (h' j)
    add h h' j := by rw [map_add, map_add, h j, h' j]
  }
  res _ _ _ _ _ h j := by rw [(hs j).res, (ht j).res, h j]
  shift _ _ _ h j := by rw [(hs j).shift, (ht j).shift, h j]
  cross _ _ _ _ _ h h' j := by rw [(hs j).cross, (ht j).cross, h j, h' j]

lemma Morph.comp {v : B.Map C} (hu : Morph a b u) (hv : Morph b c v) :
    Morph a c (fun L X i => (v L X i).comp (u L X i)) where
  res _ _ _ _ := by rw [AddMonoidHom.comp_apply, hu.res, hv.res]; rfl
  shift _ _ := by rw [AddMonoidHom.comp_apply, hu.shift, hv.shift]; rfl
  cross _ _ _ := by rw [AddMonoidHom.comp_apply, hu.cross, hv.cross]; rfl

end OAI.NumberTheory.Transcendence.Deep.Weave
