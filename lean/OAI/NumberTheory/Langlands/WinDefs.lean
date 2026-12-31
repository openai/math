module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Windows as persistence objects

A window `X : Win C` gives `X a b : C` for all reals (a,b), with
change maps `X.ch a b c d`, functorial when a ≤ c and b ≤ d
(unconstrained otherwise). The condition `Win.Exact X` asks to be
zero for b ≤ a and to cut exactly at points of the interval.
Morphisms `f` give `f.seg a b` between the corresponding intervals.
`Win.Law X r` adds a length growth condition with rate r.

For instance windows organize "slabs" or "jets" (P7 r1-2; dual variance).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Win

/-- Raw window; no conditions on intervals of negative width. -/
structure Data (C : Ac) where
  obj : ℝ → ℝ → C
  ch : ∀ a b c d, Mor (obj a b) (obj c d)
  refl (a b) : ch a b a b = aid _
  trans {a b c d e f} (hac : a ≤ c) (hbd : b ≤ d) (hce : c ≤ e) (hdf : d ≤ f) :
    ch a b c d ≫ₐ ch c d e f = ch a b e f

variable {C : Ac}

def hom (X Y : Data C) : AddSubgroup (∀ a b, Mor (X.obj a b) (Y.obj a b)) where
  carrier := {f | ∀ ⦃a b c d⦄, a ≤ c → b ≤ d →
    X.ch a b c d ≫ₐ f c d = f a b ≫ₐ Y.ch a b c d}
  zero_mem' := by simp
  add_mem' {f g} hf hg a b c d hac hbd := by
    simp only [Pi.add_apply, Mor.add_seq, Mor.seq_add, hf hac hbd, hg hac hbd]
  neg_mem' {f} hf a b c d hac hbd := by
    simp only [Pi.neg_apply, Mor.neg_seq, Mor.seq_neg, hf hac hbd]

@[instance_reducible]
def zero (C : Ac) : Data C where
  obj _ _ := 0
  ch _ _ _ _ := aid _
  refl _ _ := rfl
  trans _ _ _ _ := Mor.aid_seq _

@[instance_reducible]
def plus (X Y : Data C) : Data C where
  obj a b := bip (X.obj a b) (Y.obj a b)
  ch a b c d := bip.map (X.ch a b c d) (Y.ch a b c d)
  refl a b := by rw [X.refl, Y.refl, bip.map_aid]
  trans h k l m := by rw [bip.map_seq_map, X.trans h k l m, Y.trans h k l m]

theorem hom_ext {X Y : Data C} {f g : hom X Y} (h : ∀ a b, f.val a b = g.val a b) : f = g :=
  Subtype.ext (funext fun a => funext (h a))

end Win

open Win in
/-- Persistence modules over pairs of real endpoints. -/
@[instance_reducible]
def Win (C : Ac) : Ac where
  Carrier := Data C
  Hom X Y := hom X Y
  id X := ⟨fun _ _ => aid _, fun _ _ _ _ _ _ => by simp⟩
  seq f g := ⟨fun a b => f.val a b ≫ₐ g.val a b, fun _ _ _ _ h k => by
    dsimp only
    rw [← Mor.seq_assoc, f.property h k, Mor.seq_assoc, g.property h k, Mor.seq_assoc]⟩
  id_seq f := hom_ext fun _ _ => Mor.aid_seq _
  seq_id f := hom_ext fun _ _ => Mor.seq_aid _
  seq_assoc f g h := hom_ext fun _ _ => Mor.seq_assoc _ _ _
  add_seq f f' g := hom_ext fun a b => Mor.add_seq (f.val a b) (f'.val a b) (g.val a b)
  seq_add f g g' := hom_ext fun a b => Mor.seq_add (f.val a b) (g.val a b) (g'.val a b)
  zero := zero C
  id_zero := hom_ext fun _ _ => Mor.aid_zero C
  plus := plus
  fst := ⟨fun _ _ => bip.fst, fun _ _ _ _ _ _ => bip.map_fst _ _⟩
  snd := ⟨fun _ _ => bip.snd, fun _ _ _ _ _ _ => bip.map_snd _ _⟩
  inl := ⟨fun _ _ => bip.inl, fun _ _ _ _ _ _ => (bip.inl_map _ _).symm⟩
  inr := ⟨fun _ _ => bip.inr, fun _ _ _ _ _ _ => (bip.inr_map _ _).symm⟩
  inl_fst X Y := hom_ext fun _ _ => bip.inl_fst _ _
  inl_snd X Y := hom_ext fun _ _ => bip.inl_snd _ _
  inr_fst X Y := hom_ext fun _ _ => bip.inr_fst _ _
  inr_snd X Y := hom_ext fun _ _ => bip.inr_snd _ _
  total X Y := hom_ext fun _ _ => bip.total _ _

variable {C D : Ac} {X Y Z : Win C}

/-- Window evaluation (function coercion). -/
@[instance_reducible]
def Ac.Obj.seg (X : Win C) : ℝ → ℝ → C := Win.Data.obj X

instance : CoeFun (Win C) (fun _ => ℝ → ℝ → C) := ⟨Ac.Obj.seg⟩

/-- Change of interval, used when a ≤ c and b ≤ d. -/
def Ac.Obj.ch (X : Win C) (a b c d : ℝ) : Mor (X a b) (X c d) :=
  Win.Data.ch X a b c d

@[simp]
theorem Ac.Obj.ch_self (X : Win C) (a b : ℝ) : X.ch a b a b = aid _ :=
  Win.Data.refl X a b

theorem Ac.Obj.ch_trans (X : Win C) {a b c d e f : ℝ}
    (hac : a ≤ c) (hbd : b ≤ d) (hce : c ≤ e) (hdf : d ≤ f) :
    X.ch a b c d ≫ₐ X.ch c d e f = X.ch a b e f :=
  Win.Data.trans X hac hbd hce hdf

/-- Component of a morphism between windows. -/
def Mor.seg (f : Mor X Y) (a b : ℝ) : Mor (X a b) (Y a b) :=
  (show Win.hom X Y from f).val a b

theorem Mor.seg_nat (f : Mor X Y) {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    X.ch a b c d ≫ₐ f.seg c d = f.seg a b ≫ₐ Y.ch a b c d :=
  (show Win.hom X Y from f).property hac hbd

theorem Mor.seg_ext {f g : Mor X Y} (h : ∀ a b, f.seg a b = g.seg a b) : f = g :=
  Win.hom_ext h

namespace Win

@[instance_reducible]
def mk (obj : ℝ → ℝ → C)
    (ch : ∀ a b c d, Mor (obj a b) (obj c d))
    (refl : ∀ a b, ch a b a b = aid _)
    (trans : ∀ {a b c d e f}, a ≤ c → b ≤ d → c ≤ e → d ≤ f →
      ch a b c d ≫ₐ ch c d e f = ch a b e f) : Win C :=
  Data.mk obj ch refl trans

@[instance_reducible]
def mkMor (f : ∀ a b, Mor (X a b) (Y a b))
    (nat : ∀ {a b c d}, a ≤ c → b ≤ d →
      X.ch a b c d ≫ₐ f c d = f a b ≫ₐ Y.ch a b c d) : Mor X Y :=
  (⟨f, @nat⟩ : hom X Y)

/-- Evaluation functor. -/
@[instance_reducible]
def eval (C : Ac) (a b : ℝ) : AF (Win C) C where
  obj X := X a b
  map f := f.seg a b
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- Apply an additive functor to a window. -/
@[instance_reducible]
def map (F : AF C D) : AF (Win C) (Win D) where
  obj X := mk (fun a b => F (X a b)) (fun a b c d => F.map (X.ch a b c d))
    (by simp) (fun h i j k => by rw [← F.map_seq, X.ch_trans h i j k])
  map f := mkMor (fun a b => F.map (f.seg a b)) (fun h k => by
    change F.map _ ≫ₐ _ = _ ≫ₐ F.map _
    rw [← F.map_seq, ← F.map_seq, f.seg_nat h k])
  map_aid _ := Mor.seg_ext fun _ _ => F.map_aid _
  map_seq f g := Mor.seg_ext fun a b => F.map_seq (f.seg a b) (g.seg a b)
  map_add f g := Mor.seg_ext fun a b => F.map_add (f.seg a b) (g.seg a b)

/-- Reindex by a nondecreasing real function. -/
@[instance_reducible]
def reindex (C : Ac) (t : ℝ → ℝ) (ht : Monotone t) : AF (Win C) (Win C) where
  obj X := mk (fun a b => X (t a) (t b)) (fun _ _ _ _ => X.ch _ _ _ _)
    (fun _ _ => X.ch_self _ _) (fun h i j k => X.ch_trans (ht h) (ht i) (ht j) (ht k))
  map f := mkMor (fun _ _ => f.seg _ _) (fun h k => f.seg_nat (ht h) (ht k))
  map_aid _ := Mor.seg_ext fun _ _ => rfl
  map_seq _ _ := Mor.seg_ext fun _ _ => rfl
  map_add _ _ := Mor.seg_ext fun _ _ => rfl

/-- Shift to the interval [a+s, b+s] on each [a,b]. -/
@[instance_reducible]
def shift (C : Ac) (s : ℝ) : AF (Win C) (Win C) :=
  reindex C (· + s) (fun _ _ h => by simpa)

variable [Abel C]

/-- Exact cutting into a lower subobject and an upper quotient. -/
structure Exact (X : Win C) : Prop where
  zero {a b} (h : b ≤ a) : aid (X a b) = 0
  cut {a b c} (h : a ≤ b) (k : b ≤ c) :
    ShortExactA (X.ch a b a c) (X.ch a c b c)

/-- An exact window with constant length rate. -/
structure Law [Measured C] (X : Win C) (r : ℝ) : Prop extends Exact X where
  len {a b} (h : a ≤ b) : Langlands.len C (X a b) = (b - a) * r

/-- Sub-persistence condition on a family of subobjects. -/
def IsSub (X : Win C) (S : ∀ a b, Sb (X a b)) : Prop :=
  ∀ ⦃a b c d⦄, a ≤ c → b ≤ d → (X.ch a b c d).push (S a b) ≤ S c d

/-- A sub-window strictly compatible with cuts, with prescribed length rate. -/
structure Strict [Measured C] (X : Win C) (S : ∀ a b, Sb (X a b)) (r : ℝ) : Prop where
  isSub : IsSub X S
  pull {a b c} (h : a ≤ b) (k : b ≤ c) :
    (X.ch a b a c).pull (S a c) = S a b
  push {a b c} (h : a ≤ b) (k : b ≤ c) :
    (X.ch a c b c).push (S a c) = S b c
  len {a b} (h : a ≤ b) : (Langlands.len C).sb (S a b) = (b - a) * r

end Win

end OAI.NumberTheory.Langlands
