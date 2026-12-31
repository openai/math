module

public import OAI.NumberTheory.Langlands.LMS.Frame

/-! # Points as invariant representatives with a spectator -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Frame

variable {C : Ac} [Tensor C] [Rows C]

/-- A point after spectator stabilization. -/
@[ext] structure Stamp (S : LMS C) (A : Row C) where
  Rep {D} : S (A * D) → Prop
  single : ∃ D, ∃ x : S (A * D), Rep x
  iff {D E} {x : S (A * D)} {y : S (A * E)} : Rep x → (Rep y ↔ Match y x)

namespace Stamp

variable {S T : LMS C} {A B K L D E F : Row C}
  {X : Stamp S A} {x : S (A * D)}

instance : Zero (Stamp S A) where
  zero := {
    Rep := (· = 0)
    single := ⟨1, 0, rfl⟩
    iff := by
      rintro D E x y rfl
      exact ⟨by rintro rfl; exact match_zero .., fun h => h.unique (match_zero ..)⟩
  }

instance : Nonempty (Stamp S A) := ⟨0⟩

theorem rep_zero : (0 : Stamp S A).Rep (0 : S (A * D)) := rfl

theorem Rep.agree (h : X.Rep x) {y : S (A * E)} (k : X.Rep y) : Match x y := (X.iff k).mp h

theorem Rep.eq_iff (h : X.Rep x) {Y : Stamp S A} {y : S (A * D)} (k : Y.Rep y) :
    X = Y ↔ x = y := by
  constructor
  · rintro rfl
    exact (h.agree k).unique (k.agree k)
  · rintro rfl
    ext
    exact (X.iff h).trans (Y.iff k).symm

section

variable [Rules S]

theorem Rep.more (h : X.Rep x) (E : Row C) : X.Rep (more E x) :=
  (X.iff h).mpr ((Rules.more_match ..).mpr (h.agree h))

theorem Rep.rename (h : X.Rep x) (e : D.Iso E) : X.Rep (rename e x) :=
  (X.iff h).mpr ((Rules.rename_match ..).mpr (h.agree h))

theorem Rep.again (h : X.Rep x) (E : Row C) : X.Rep (again E x) :=
  (h.more E).rename _

theorem two (X : Stamp S A) (Y : Stamp S B) :
    ∃ D, ∃ x : S (A * D), ∃ y : S (B * D), X.Rep x ∧ Y.Rep y := by
  obtain ⟨D,x,h⟩ := X.single
  obtain ⟨E,y,k⟩ := Y.single
  exact ⟨D * E, _, _, h.more E, k.again D⟩

theorem three (X : Stamp S A) (Y : Stamp S B) (Z : Stamp S K) :
    ∃ D, ∃ x : S (A * D), ∃ y : S (B * D), ∃ z : S (K * D),
      X.Rep x ∧ Y.Rep y ∧ Z.Rep z := by
  obtain ⟨D,x,y,h,k⟩ := two X Y
  obtain ⟨E,z,l⟩ := Z.single
  exact ⟨D * E, _, _, _, h.more E, k.more E, l.again D⟩

theorem four (X : Stamp S A) (Y : Stamp S B) (Z : Stamp S K) (W : Stamp S L) :
    ∃ D, ∃ x : S (A * D), ∃ y : S (B * D), ∃ z : S (K * D), ∃ w : S (L * D),
      X.Rep x ∧ Y.Rep y ∧ Z.Rep z ∧ W.Rep w := by
  obtain ⟨D,x,y,h,k⟩ := two X Y
  obtain ⟨E,z,w,l,m⟩ := two Z W
  exact ⟨D * E, _, _, _, _, h.more E, k.more E, l.again D, m.again D⟩

theorem issue (h : Match x x) : ∃ X : Stamp S A, X.Rep x :=
  ⟨{ Rep := fun y => Match y x
     single := ⟨D,x,h⟩
     iff := fun h => ⟨fun k => k.trans h.symm, fun k => k.trans h⟩ }, h⟩

end

section

variable (f : ∀ {D : Row C}, S (A * D) → T (B * D))

def unary (X : Stamp S A) : Stamp T B :=
  Classical.epsilon fun Y => ∀ {D} {x : S (A * D)}, X.Rep x → Y.Rep (f x)

theorem Rep.unary [Rules T] (h : X.Rep x)
    (p : ∀ {D E} {x : S (A * D)} {y : S (A * E)}, Match x y → Match (f x) (f y)) :
    (unary f X).Rep (f x) := by
  obtain ⟨Y,g⟩ := issue (p (h.agree h))
  exact Classical.epsilon_spec
    (p := fun Z : Stamp T B => ∀ {D} {x : S (A * D)}, X.Rep x → Z.Rep (f x))
    ⟨Y, fun k => (Y.iff g).mpr (p (k.agree h))⟩ h

end

section

variable (f : ∀ {D : Row C}, S (A * D) → S (B * D) → S (K * D))

def binary (X : Stamp S A) (Y : Stamp S B) : Stamp S K :=
  Classical.epsilon fun Z => ∀ {D} {x : S (A * D)} {y : S (B * D)},
    X.Rep x → Y.Rep y → Z.Rep (f x y)

theorem Rep.binary [Rules S] (h : X.Rep x) {Y : Stamp S B} {y : S (B * D)} (k : Y.Rep y)
    (p : ∀ {D E} {x : S (A * D)} {x' : S (A * E)} {y : S (B * D)} {y' : S (B * E)},
      Match x x' → Match y y' → Match (f x y) (f x' y')) :
    (binary f X Y).Rep (f x y) := by
  obtain ⟨Z,g⟩ := issue (p (h.agree h) (k.agree k))
  exact Classical.epsilon_spec
    (p := fun W : Stamp S K => ∀ {D} {x : S (A * D)} {y : S (B * D)},
      X.Rep x → Y.Rep y → W.Rep (f x y))
    ⟨Z, fun a b => (Z.iff g).mpr (p (a.agree h) (b.agree k))⟩ h k

end

def act (e : A.Iso B) : Stamp S A → Stamp S B := unary (via e)

def sum (m : A.Same B) : Stamp S A → Stamp S B → Stamp S m.sum := binary (both m)

def mul (X : Stamp S A) (Y : Stamp S B) : Stamp S (A * B) :=
  Classical.epsilon fun Z => ∀ {D E} {x : S (A * D)} {y : S (B * E)},
    X.Rep x → Y.Rep y → Z.Rep (weave x y)

def unit (x : S A) : Stamp S A :=
  Classical.epsilon fun X => ∀ D, X.Rep (pad D x)

variable [Rules S] {Y : Stamp S B}

theorem Rep.act (h : X.Rep x) (e : A.Iso B) :
    (act e X).Rep (via e x) :=
  h.unary (via e) (fun g => g.via e)

theorem Rep.sum (h : X.Rep x) {y : S (B * D)} (k : Y.Rep y) (m : A.Same B) :
    (sum m X Y).Rep (both m x y) :=
  h.binary (both m) k (fun a b => a.both b m)

theorem Rep.mul (h : X.Rep x) {y : S (B * E)} (k : Y.Rep y) :
    (mul X Y).Rep (weave x y) := by
  obtain ⟨Z,g⟩ := issue ((h.agree h).weave (k.agree k))
  exact Classical.epsilon_spec
    (p := fun W : Stamp S (A * B) => ∀ {D E} {x : S (A * D)} {y : S (B * E)},
      X.Rep x → Y.Rep y → W.Rep (weave x y))
    ⟨Z, fun a b => (Z.iff g).mpr ((a.agree h).weave (b.agree k))⟩ h k

theorem rep_unit (x : S A) (D : Row C) : (unit x).Rep (pad D x) := by
  obtain ⟨X,g⟩ := issue (pad_match x D D)
  exact Classical.epsilon_spec
    (p := fun Z : Stamp S A => ∀ D, Z.Rep (pad D x))
    ⟨X, fun _ => (X.iff g).mpr (pad_match ..)⟩ D

end Stamp
end OAI.NumberTheory.Langlands.LMS.Frame
