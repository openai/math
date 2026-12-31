module

public import OAI.NumberTheory.Langlands.UFrame.Germ
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Scale
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Wire

/-!
# Internal sparse matrices

Here as on the printed page it is useful to reason by giving representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Matrix Kronecker Classical

/-- An index type, finite at each outer scale; syntax to have a small type of
objects and direct sums and products computed literally. -/
inductive Col
| unit
| atom (size : ℕ → ℕ)
| sum (x y : Col)
| mul (x y : Col)

namespace Col

/-- Raw indices. -/
@[implicit_reducible]
def Raw (X : Col) (n : ℕ) : Type :=
  @Col.rec (fun _ => Type) Unit (fun s => Fin (s n)) (fun _ _ => Sum) (fun _ _ => Prod) X

instance ft (X : Col) (n : ℕ) : Fintype (X.Raw n) :=
  @Col.rec (fun X => Fintype (X.Raw n)) (inferInstanceAs (Fintype Unit))
    (fun s => inferInstanceAs (Fintype (Fin (s n))))
    (fun X Y _ _ => inferInstanceAs (Fintype (X.Raw n ⊕ Y.Raw n)))
    (fun X Y _ _ => inferInstanceAs (Fintype (X.Raw n × Y.Raw n))) X

abbrev Mat (X Y : Col) (n : ℕ) := Matrix (Y.Raw n) (X.Raw n) ℤ
abbrev Fam (X Y : Col) := ∀ n, Mat X Y n

variable {X Y Z W : Col}

/-- A family of matrices: on a large set, plus-minus sum, with fixed number of
summands, of partial permutations. -/
inductive Thin : Fam X Y → Prop
| atom {f} (h : ∀ᶠ n in u.f, Partial (f n)) : Thin f
| add {f g} : Thin f → Thin g → Thin (f + g)
| neg {f} : Thin f → Thin (-f)
| congr {f g} : Thin f → (∀ᶠ n in u.f, f n = g n) → Thin g

namespace Thin

lemma zero : Thin (0 : Fam X Y) :=
  .atom (Eventually.of_forall fun _ => by constructor <;> simp)

lemma one (X : Col) : Thin (fun n => (1 : Mat X X n)) :=
  .atom (Eventually.of_forall fun _ => .one _)

lemma transpose {f : Fam X Y} (hf : Thin f) : Thin (X := Y) (Y := X) (fun n => (f n)ᵀ) := by
  induction hf with
  | atom h => exact .atom (h.mono fun _ hn => hn.transpose)
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | congr _ h ih => exact ih.congr (h.mono fun _ hn => congrArg _ hn)

/-- Closure under pointwise bilinear maps. -/
lemma binary {P Q : Col}
    (b : ∀ n, Mat X Y n → Mat Z W n → Mat P Q n)
    (l : ∀ {n} f g h, b n (f + g) h = b n f h + b n g h)
    (r : ∀ {n} f g h, b n f (g + h) = b n f g + b n f h)
    (atom : ∀ {n f g}, Partial f → Partial g → Partial (b n f g))
    {f g} (hf : Thin f) (hg : Thin g) : Thin (fun n => b n (f n) (g n)) := by
  induction hf with
  | @atom f h =>
    induction hg with
    | atom k => exact .atom ((h.and k).mono fun _ hk => atom hk.1 hk.2)
    | add _ _ i j =>
      exact (i.add j).congr (Eventually.of_forall fun _ => (r ..).symm)
    | neg _ i =>
      exact i.neg.congr (Eventually.of_forall fun n =>
        (map_neg (AddMonoidHom.mk' (b n (f n)) (r _)) _).symm)
    | congr _ k i => exact i.congr (k.mono fun _ e => congrArg _ e)
  | add _ _ i j =>
    exact (i.add j).congr (Eventually.of_forall fun _ => (l ..).symm)
  | neg _ i =>
    exact i.neg.congr (Eventually.of_forall fun n =>
      (map_neg (AddMonoidHom.mk' (fun z => b n z (g n)) (fun _ _ => l ..)) _).symm)
  | congr _ k i => exact i.congr (k.mono fun n e => congrArg (fun z => b n z (g n)) e)

lemma seq {f : Fam X Y} {g : Fam Y Z} (hf : Thin f) (hg : Thin g) :
    Thin (X := X) (Y := Z) (fun n => g n * f n) :=
  binary (fun _ => (· * ·)) (fun _ _ _ => Matrix.add_mul ..)
    (fun _ _ _ => Matrix.mul_add ..) Partial.mul hg hf

lemma kron {f : Fam X Y} {g : Fam Z W} (hf : Thin f) (hg : Thin g) :
    Thin (X := X.mul Z) (Y := Y.mul W) (fun n => f n ⊗ₖ g n) :=
  binary (P := X.mul Z) (Q := Y.mul W) (fun _ => (· ⊗ₖ ·))
    (fun _ _ _ => Matrix.add_kronecker ..)
    (fun _ _ _ => Matrix.kronecker_add ..) Partial.kron hf hg

end Thin

/-- Arrows. -/
structure Arr (X Y : Col) where
  mat : u.Germ (Mat X Y)
  ok : Thin mat.rep

namespace Arr

abbrev cls (f : Fam X Y) (hf : Thin f) : Arr X Y :=
  ⟨u.cls f, hf.congr ((UFrame.Germ.rep_cls f).mono fun _ e => e.symm)⟩

lemma ext {a b : Arr X Y} (h : a.mat = b.mat) : a = b := by cases a; cases b; congr

def Rep (a : Arr X Y) (f : Fam X Y) : Prop := u.cls f = a.mat

lemma rep_cls (f : Fam X Y) (hf : Thin f) : (cls f hf).Rep f := rfl

@[elab_as_elim]
lemma ind {P : Arr X Y → Prop} (a : Arr X Y) (h : ∀ f hf, P (cls f hf)) : P a :=
  show P a from (ext (a := cls a.mat.rep a.ok) a.mat.cls_rep) ▸ h _ a.ok

def unary (op : ∀ n, Mat X Y n → Mat Z W n)
    (good : ∀ f, Thin f → Thin (fun n => op n (f n))) (a : Arr X Y) : Arr Z W where
  mat := u.map op a.mat
  ok := by
    induction a using ind with | _ f hf =>
    exact (good f hf).congr ((UFrame.Germ.rep_cls _).mono fun _ e => e.symm)

def binary {P Q : Col} (op : ∀ n, Mat X Y n → Mat Z W n → Mat P Q n)
    (good : ∀ f g, Thin f → Thin g → Thin (fun n => op n (f n) (g n)))
    (a : Arr X Y) (b : Arr Z W) : Arr P Q where
  mat := u.map₂ op a.mat b.mat
  ok := by
    induction a using ind with | _ f hf =>
    induction b using ind with | _ g hg =>
    exact (good f g hf hg).congr ((UFrame.Germ.rep_cls _).mono fun _ e => e.symm)

instance : Zero (Arr X Y) := ⟨cls 0 .zero⟩
instance : Neg (Arr X Y) := ⟨unary (fun _ x => -x) (fun _ => Thin.neg)⟩
instance : Add (Arr X Y) := ⟨binary (fun _ => (· + ·)) (fun _ _ => Thin.add)⟩

def id (X : Col) : Arr X X := cls _ (Thin.one X)

def T : Arr X Y → Arr Y X := unary (fun _ x => xᵀ) (fun _ => Thin.transpose)

def seq : Arr X Y → Arr Y Z → Arr X Z :=
  binary (fun _ x y => y * x) (fun _ _ => Thin.seq)

def kron : Arr X Y → Arr Z W → Arr (X.mul Z) (Y.mul W) :=
  binary (fun _ => (· ⊗ₖ ·)) (fun _ _ => Thin.kron)

namespace Rep

variable {a b : Arr X Y} {f g : Fam X Y}

lemma eq (ha : a.Rep f) (hb : b.Rep g) (h : ∀ᶠ n in u.f, f n = g n) : a = b :=
  ext (ha.symm.trans ((u.cls_eq.mpr h).trans hb))

lemma eq_of (ha : a.Rep f) (hb : b.Rep g) (h : ∀ n, f n = g n) : a = b :=
  ha.eq hb (Eventually.of_forall h)

lemma zero : (0 : Arr X Y).Rep 0 := rfl
lemma id (X : Col) : (Arr.id X).Rep (fun _ => 1) := rfl

lemma rep (a : Arr X Y) : a.Rep a.mat.rep := a.mat.cls_rep

lemma neg (ha : a.Rep f) : (-a).Rep (-f) :=
  congrArg (u.map (fun _ x => -x)) ha

lemma add (ha : a.Rep f) (hb : b.Rep g) : (a + b).Rep (f + g) :=
  congrArg₂ (u.map₂ (fun _ => (· + ·))) ha hb

lemma T (ha : a.Rep f) : a.T.Rep (fun n => (f n)ᵀ) :=
  congrArg (u.map (fun _ x => xᵀ)) ha

lemma seq (ha : a.Rep f) {b : Arr Y Z} {g} (hb : b.Rep g) :
    (a.seq b).Rep (fun n => g n * f n) :=
  congrArg₂ (u.map₂ (fun _ x y => y * x)) ha hb

lemma kron (ha : a.Rep f) {b : Arr Z W} {g} (hb : b.Rep g) :
    (a.kron b).Rep (fun n => f n ⊗ₖ g n) :=
  congrArg₂ (u.map₂ (fun _ => (· ⊗ₖ ·))) ha hb

end Rep

open Rep in
instance : AddCommGroup (Arr X Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := eq_of (((rep a).add (rep b)).add (rep c))
    ((rep a).add ((rep b).add (rep c))) (fun _ => add_assoc ..)
  zero_add a := eq_of (zero.add (rep a)) (rep a) (fun _ => zero_add _)
  add_zero a := eq_of ((rep a).add zero) (rep a) (fun _ => add_zero _)
  neg_add_cancel a := eq_of ((rep a).neg.add (rep a)) zero (fun _ => neg_add_cancel _)
  add_comm a b := eq_of ((rep a).add (rep b)) ((rep b).add (rep a)) (fun _ => add_comm ..)

end Arr
end Col
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
