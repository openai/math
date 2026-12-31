module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Tooth
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.Order.Filter.Basic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Returning fusion through a tensor limit

We isolate a small abstraction (`Relay`) of the return apparatus
used to get infinite packing. It maps arrows between linked sequences
to arrows in the target, strictly respecting tensor with the
appropriate links. (These links are bridges in an arithmetic passage.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup

open CategoryTheory.Langlands

open scoped Ac
open Filter

variable {ι : Type} {l : Filter ι}

structure Relay (l : Filter ι) (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] where
  Link : (ι → C) → C → Type
  unit : Link (fun _ => tUnit C) (tUnit C)
  pair {X A Y B} : Link X A → Link Y B → Link (fun i => X i ⊗ₒ Y i) (A ⊗ₒ B)
  post {X A Y B} : Link X A → Link Y B → (∀ i, Mor (X i) (Y i)) → Mor A B
  aid' {X A} (x : Link X A) : post x x (fun _ => aid _) = aid A
  seq {X A Y B Z D} (x : Link X A) (y : Link Y B) (z : Link Z D)
      (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    post x z (fun i => f i ≫ₐ g i) = post x y f ≫ₐ post y z g
  congr {X A Y B} (x : Link X A) (y : Link Y B) (f g : ∀ i, Mor (X i) (Y i)) :
    (∀ᶠ i in l, f i = g i) → post x y f = post x y g
  tensor {X A Y B Z D W E} (x : Link X A) (y : Link Y B)
      (z : Link Z D) (w : Link W E) (f : ∀ i, Mor (X i) (Z i)) (g : ∀ i, Mor (Y i) (W i)) :
    post (pair x y) (pair z w) (fun i => f i ⊗ₐ g i) = post x z f ⊗ₐ post y w g
  assoc {X A Y B Z D} (x : Link X A) (y : Link Y B) (z : Link Z D) :
    post (pair (pair x y) z) (pair x (pair y z))
      (fun _ => (tAssoc _ _ _).hom) = (tAssoc _ _ _).hom
  braid {X A Y B} (x : Link X A) (y : Link Y B) :
    post (pair x y) (pair y x) (fun _ => (tBraid _ _).hom) = (tBraid _ _).hom
  carry {r : ℝ} (X : ι → C) : (∀ᶠ i in l, len C (X i) = r) →
    ∃ A, Nonempty (Link X A) ∧ len C A = r

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]

namespace Relay

variable (r : Relay l C)
variable {X Y Z W : ι → C} {A B D E : C}

def Sends (x : r.Link X A) (y : r.Link Y B)
    (f : ∀ i, Mor (X i) (Y i)) (a : Mor A B) : Prop :=
  r.post x y f = a

theorem sends_aid (x : r.Link X A) : r.Sends x x (fun _ => aid _) (aid _) :=
  r.aid' x

theorem sends_braid (x : r.Link X A) (y : r.Link Y B) :
    r.Sends (r.pair x y) (r.pair y x)
      (fun _ => (tBraid _ _).hom) (tBraid _ _).hom := r.braid x y

theorem sends_assoc (x : r.Link X A) (y : r.Link Y B) (z : r.Link Z D) :
    r.Sends (r.pair (r.pair x y) z) (r.pair x (r.pair y z))
      (fun _ => (tAssoc _ _ _).hom) (tAssoc _ _ _).hom := r.assoc x y z

namespace Sends
variable {r} {x : r.Link X A} {y : r.Link Y B} {z : r.Link Z D} {w : r.Link W E}

theorem eq {f g a b} (h : r.Sends x y f a) (i : r.Sends x y g b)
    (e : ∀ᶠ n in l, f n = g n) : a = b :=
  h.symm.trans ((r.congr x y f g e).trans i)

theorem seq {f a g b} (h : r.Sends x y f a) (i : r.Sends y z g b) :
    r.Sends x z (fun n => f n ≫ₐ g n) (a ≫ₐ b) :=
  (r.seq x y z f g).trans (congrArg₂ _ h i)

theorem tensor {f a g b} (h : r.Sends x z f a) (i : r.Sends y w g b) :
    r.Sends (r.pair x y) (r.pair z w) (fun n => f n ⊗ₐ g n) (a ⊗ₐ b) :=
  (r.tensor x y z w f g).trans (congrArg₂ _ h i)

theorem inverse {e : ∀ i, IsoA (X i) (Y i)} {a : IsoA A B}
    (h : r.Sends x y (fun i => (e i).hom) a.hom) :
    r.Sends y x (fun i => (e i).inv) a.inv := by
  apply a.hom_isIso.cancel_left.mp
  rw [a.hom_inv]
  refine (h.seq (show r.Sends y x _ _ from rfl)).eq (r.sends_aid x) ?_
  exact Eventually.of_forall fun i => (e i).hom_inv

end Sends

theorem sends_swap (x : r.Link X A) (y : r.Link Y B) (z : r.Link Z D) :
    r.Sends (r.pair (r.pair x y) z) (r.pair (r.pair x z) y)
      (fun _ => (tSwapRight _ _ _).hom) (tSwapRight _ _ _).hom :=
  ((r.sends_braid x y).tensor (r.sends_aid z)).seq
    ((r.sends_assoc y x z).seq (r.sends_braid y (r.pair x z)))

end Relay

/-- A tooth with no conditions; used to totalize a family of teeth
defined only on certain indices. -/
structure Raw (Z X : C) where
  Y : C
  up : Mor (Y ⊗ₒ X) Z
  down : Mor Z (Y ⊗ₒ X)

def Tooth.raw {Z X : C} (t : Tooth Z X) : Raw Z X :=
  ⟨_, t.e.hom, t.e.inv⟩

namespace Raw
variable {Z X T : C}

def Good (q : Raw Z X) : Prop := q.up ≫ₐ q.down = aid _ ∧ q.down ≫ₐ q.up = aid _

def flip (q : Raw Z X) : Mor (Z ⊗ₒ X) (Z ⊗ₒ X) :=
  q.down ▷ₐ X ≫ₐ (tSwapRight _ _ _).hom ≫ₐ q.up ▷ₐ X

def Fuse (q : Raw Z X) (s : Raw Z T) (p : Raw Z (X ⊗ₒ T)) : Prop :=
  (tAssoc Z X T).hom ≫ₐ p.flip ≫ₐ (tAssoc _ _ _).inv =
  ((tSwapRight Z X T).hom ≫ₐ s.flip ▷ₐ X ≫ₐ (tSwapRight _ _ _).inv) ≫ₐ q.flip ▷ₐ T

end Raw

namespace Relay

variable (r : Relay l C) {X Y Z : ι → C} {A B D : C}
  (x : r.Link X A) (y : r.Link Y B) (z : r.Link Z D)

theorem sends_tooth (q : ∀ i, Raw (Z i) (X i))
    (good : ∀ᶠ i in l, (q i).Good)
    (b : ℝ) (sz : ∀ᶠ i in l, len C (q i).Y = b) :
    ∃ t : Tooth D A, r.Sends (r.pair z x) (r.pair z x)
      (fun i => (q i).flip) t.flip := by
  obtain ⟨E,⟨w⟩,-⟩ := r.carry _ sz
  let up := r.post (r.pair w x) z (fun i => (q i).up)
  let dn := r.post z (r.pair w x) (fun i => (q i).down)
  have u : r.Sends (r.pair w x) z _ up := rfl
  have d : r.Sends z (r.pair w x) _ dn := rfl
  refine ⟨⟨E,⟨up,dn,?_,?_⟩⟩,?_⟩
  · exact (u.seq d).eq (r.sends_aid _) (good.mono fun _ h => h.1)
  · exact (d.seq u).eq (r.sends_aid _) (good.mono fun _ h => h.2)
  · exact (d.tensor (r.sends_aid x)).seq
      ((r.sends_swap w x x).seq (u.tensor (r.sends_aid x)))

theorem fuse
    {q : ∀ i, Raw (Z i) (X i)} {s : ∀ i, Raw (Z i) (Y i)}
    {p : ∀ i, Raw (Z i) (X i ⊗ₒ Y i)}
    {t : Tooth D A} {u : Tooth D B} {v : Tooth D (A ⊗ₒ B)}
    (hx : r.Sends (r.pair z x) (r.pair z x) (fun i => (q i).flip) t.flip)
    (hy : r.Sends (r.pair z y) (r.pair z y) (fun i => (s i).flip) u.flip)
    (hp : r.Sends (r.pair z (r.pair x y)) (r.pair z (r.pair x y)) (fun i => (p i).flip) v.flip)
    (h : ∀ᶠ i in l, (q i).Fuse (s i) (p i)) :
    t.Fuse u v := by
  have a := r.sends_assoc z x y
  have b := r.sends_swap z x y
  exact (a.seq (hp.seq a.inverse)).eq
    ((b.seq ((hy.tensor (r.sends_aid x)).seq b.inverse)).seq (hx.tensor (r.sends_aid y))) h

