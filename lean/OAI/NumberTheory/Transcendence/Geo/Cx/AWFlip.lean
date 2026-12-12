module

public import OAI.NumberTheory.Transcendence.Geo.Cx.AW
public import OAI.NumberTheory.Transcendence.Geo.Cx.SemiFlip
import Mathlib.Tactic.Abel

/-!
# Symmetry of Alexander–Whitney products

On semicosimplicial complexes, we give a natural pairing homotopy comparing
the two orders of multiplication (without requiring codegeneracies).
We apply the universal identity `alt_aw_flip` proved in `SemiFlip`.

See `Semi.Product.flipHomotopy`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower.Product

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
  {T : Tower X} {U : Tower Y} {V : Tower Z}
  {X' : ℕ → Cx} {Y' : ℕ → Cx} {Z' : ℕ → Cx}
  {T' : Tower X'} {U' : Tower Y'} {V' : Tower Z'}
  {a b n : ℕ} {R : Type*} [Ring R]
  {i j k : ℤ}

/-- Horizontal homotopy (row homotopy by pairings). -/
structure RowHomotopy (P Q : Product T U V) extends Diagonal T U V 1 where
  zero {i j k : ℤ} (e : i+j=k) (x : (X 0).E i) (y : (Y 0).E j) :
    (P.app (zero_add 0)).f e x y - (Q.app (zero_add 0)).f e x y =
      (term (show 1+0=0+1 from rfl)).f e ((T.d 0).f _ x) y + (term (zero_add (0+1))).f e x ((U.d 0).f _ y)
  succ {a b n : ℕ} (h : a+b=n+1) {i j k : ℤ} (e : i+j=k) (x : (X a).E i) (y : (Y b).E j) :
    (P.app h).f e x y - (Q.app h).f e x y =
      (V.d n).f _ ((term h).f e x y) +
        ((term (by omega)).f e ((T.d a).f _ x) y +
          sign a • (term (by omega)).f e x ((U.d b).f _ y))

namespace RowHomotopy

variable {P Q : Product T U V} {P' Q' : Product T' U' V'}

lemma cuts_sub {A : Type*} [AddCommGroup A] (f g : ∀ a b, a+b=n → A) :
    cuts n (fun a b h => f a b h - g a b h) = cuts n f - cuts n g := by
  simp [cuts,Finset.sum_sub_distrib]

lemma hor (H : RowHomotopy P Q) {i' j' k' : ℤ}
    (h : i+j=k') (hi : i+1=i') (hj : j+1=j') (hk : k+1=k')
    (x : T.tot.E i) (y : U.tot.E j) :
    P.tot.f h x y - Q.tot.f h x y =
      V.hor hk (H.conv (by omega) x y) +
        (H.conv (by omega) (T.hor hi x) y + sign i • H.conv (by omega) x (U.hor hj y)) := by
  ext m
  rw [map_sub,eval_tot,eval_tot,map_add,
    H.eval_conv_hor (m := m) (by omega) (by omega)]
  cases m with
  | zero =>
    simp
    exact H.zero ..
  | succ m =>
    rw [Diagonal.eval_hor_conv, ← cuts_sub, ← cuts_add]
    apply cuts_congr
    intros
    rw [← smul_sub, H.succ, smul_add]

def tot (H : RowHomotopy P Q) : Pairing.Homotopy P.tot Q.tot where
  s h := H.conv (by omega)
  d_s h hi hj hk x y := by
    rw [H.hor _ hi hj hk]
    simp only [tot_d,AddMonoidHom.add_apply,map_add,smul_add]
    rw [Diagonal.ver_conv _ _ hi hj,Nat.cast_one,sign_one,neg_one_smul]
    abel

lemma maps_tot {H : RowHomotopy P Q} {H' : RowHomotopy P' Q'}
    {f : T.Hom T'} {g : U.Hom U'} {l : V.Hom V'}
    (hm : ∀ {a b n} (h : a+b=n+1),
      (H.term h).Maps (H'.term h) (f.app a) (g.app b) (l.app n)) :
    H.tot.Maps H'.tot f.tot g.tot l.tot := by
  intro i j k h x y
  exact H.map_conv hm (by omega) x y

lemma bilinear_tot [∀ a, (X a).Scalar R] [T.IsLinear R] [∀ b, (Y b).Scalar R] [U.IsLinear R]
    [∀ n, (Z n).Scalar R] [V.IsLinear R]
    {H : RowHomotopy P Q}
    (hH : ∀ {a b n} (h : a+b=n+1), (H.term h).Bilinear R) : H.tot.Bilinear R := by
  constructor
  · intro i j k h r x y
    exact H.conv_smul_left (fun _ => (hH _).left) (by omega) r x y
  · intro i j k h r x y
    exact H.conv_smul_right (fun _ => (hH _).right) (by omega) r x y

end RowHomotopy
end Tower.Product

namespace Semi.Product

open CategoryTheory Simplicial

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
  {F : Semi X} {G : Semi Y} {J : Semi Z}
  {X' : ℕ → Cx} {Y' : ℕ → Cx} {Z' : ℕ → Cx}
  {F' : Semi X'} {G' : Semi Y'} {J' : Semi Z'}
  {a b n : ℕ} {i j k : ℤ} {R : Type*} [Ring R]

lemma shff_f {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B] (h : a+b=n+1)
    (φ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A →+ B) (x : A) :
    shff h φ x = shff h (fun f g => φ f g x) :=
  map_shff (AddMonoidHom.eval x) h φ

variable (P : Product F G J)

def shffTerm (h : a+b=n+1) : Pairing (X a) (Y b) (Z n) :=
  shff h (fun f g => (P.app n).pre (F.map f) (G.map g))

lemma shffTerm_f (h : a+b=n+1) (e : i+j=k) (x : (X a).E i) (y : (Y b).E j) :
    (P.shffTerm h).f e x y =
      shff h (fun f g => (P.app n).f e ((F.map f).f _ x) ((G.map g).f _ y)) := by
  rw [← Pairing.fAdd_apply, shffTerm, map_shff, shff_f, shff_f]
  rfl

@[simp] lemma shffTerm_zero_left (h : 0+b=n+1) : P.shffTerm h = 0 := shff_zero_left ..
@[simp] lemma shffTerm_zero_right (h : a+0=n+1) : P.shffTerm h = 0 := shff_zero_right ..

lemma flip_pair (h : a+b=n) (e : i+j=k) (x : (X a).E i) (y : (Y b).E j) :
    (P.flip.aw.flip.app h).f e x y =
      sign ((a:ℤ)*b) • (P.app n).f e
        ((F.map (back ((add_comm b a).trans h))).f _ x)
        ((G.map (front ((add_comm b a).trans h))).f _ y) := by
  simp [mul_comm i j]

def row : Tower.Product.RowHomotopy P.aw P.flip.aw.flip where
  term := P.shffTerm
  zero _ _ _ := by rw [flip_pair]; simp
  succ {a b n} h := by
    intro i j k e x y
    have comm (p : Fin (n+2)) := P.comm p e
    rw [flip_pair]
    simpa [shffTerm_f,tower_d,map_comp_f, comm,add_assoc, shff_alt] using
      alt_aw_flip h (fun f g => (P.app (n+1)).f e ((F.map f).f _ x) ((G.map g).f _ y))

@[simp] lemma row_term (h : a+b=n+1) : P.row.term h = P.shffTerm h := rfl

/-- Comparing totalization after flipping with flipping after totalization. -/
def flipHomotopy : Pairing.Homotopy P.flip.tot P.tot.flip :=
  P.flip.row.tot.trans <| .ofEq (by rw [Tower.Product.tot_flip, flip_flip]; rfl)

lemma flipHomotopy_s (e : i+j-1=k) :
    P.flipHomotopy.s e = P.flip.row.conv (by omega) := by
  simp [flipHomotopy]; rfl

variable {P}

lemma Maps.flip {Q : Product F' G' J'} {f : F.Hom F'} {g : G.Hom G'} {l : J.Hom J'}
    (hm : P.Maps Q f g l) : P.flip.Maps Q.flip g f l := fun n => (hm n).flip

lemma Maps.shffTerm {Q : Product F' G' J'} {f : F.Hom F'} {g : G.Hom G'} {l : J.Hom J'}
    (hm : P.Maps Q f g l) (h : a+b=n+1) :
    (P.shffTerm h).Maps (Q.shffTerm h) (f.app a) (g.app b) (l.app n) := by
  intro i j k e x y
  simp [shffTerm_f, hm n e]

lemma Maps.flipHomotopy {Q : Product F' G' J'} {f : F.Hom F'} {g : G.Hom G'} {l : J.Hom J'}
    (hm : P.Maps Q f g l) :
    P.flipHomotopy.Maps Q.flipHomotopy g.tot f.tot l.tot := by
  intro i j k e y x
  rw [flipHomotopy_s, flipHomotopy_s]
  exact P.flip.row.map_conv (D' := Q.flip.row.toDiagonal) (f := g.tower) (g := f.tower)
    (l := l.tower) (fun h => hm.flip.shffTerm h) (by omega) y x

section
variable [∀ a, (X a).Scalar R] [∀ b, (Y b).Scalar R] [∀ n, (Z n).Scalar R]

lemma Bilinear.flip (hp : P.Bilinear R) : P.flip.Bilinear R := fun n => (hp n).flip

variable [F.IsLinear R] [G.IsLinear R]

lemma Bilinear.shffTerm (hp : P.Bilinear R) (h : a+b=n+1) : (P.shffTerm h).Bilinear R := by
  constructor <;> intro i j k e r x y
  · simp [shffTerm_f,(hp n).left e,shff_smul]
  · simp [shffTerm_f,(hp n).right e,shff_smul]

lemma Bilinear.flipHomotopy [J.IsLinear R] (hp : P.Bilinear R) :
    P.flipHomotopy.Bilinear R :=
  Pairing.Homotopy.Bilinear.trans
    (Tower.Product.RowHomotopy.bilinear_tot (H := P.flip.row)
      (fun h => hp.flip.shffTerm h)) (Pairing.Homotopy.bilinear_ofEq _)

end

variable (P)
open scoped Tower

@[simp] lemma flipHomotopy_entry_left {i' : ℤ} (e : i+j-1=k) (u : i'=Tower.vdeg i 0)
    (y : (Y 0).E i') (x : F.tot.E j) :
    P.flipHomotopy.s e (G.tower.entry 0 u y) x = 0 := by
  ext n
  rw [flipHomotopy_s, Tower.Diagonal.eval_entry_left _ _ (zero_add (n+1))]
  simp

@[simp] lemma flipHomotopy_entry_right {j' : ℤ} (e : i+j-1=k) (u : j'=Tower.vdeg j 0)
    (y : G.tot.E i) (x : (X 0).E j') :
    P.flipHomotopy.s e y (F.tower.entry 0 u x) = 0 := by
  ext n
  rw [flipHomotopy_s, Tower.Diagonal.eval_entry_right _ _ (add_zero (n+1))]
  simp

@[simp] lemma eval_zero_flipHomotopy (e : i+j-1=k) (y : G.tot.E i) (x : F.tot.E j) :
    Tower.eval 0 (P.flipHomotopy.s e y x) = 0 := by
  rw [flipHomotopy_s,Tower.Diagonal.eval_conv]
  apply Tower.cuts_eq_zero
  intro a b h
  obtain rfl|rfl : a = 0 ∨ b = 0 := by omega
  all_goals simp

lemma inFil_flipHomotopy (e : i+j-1=k) {y : G.tot.E i} {x : F.tot.E j}
    (hy : Tower.InFil a y) (hx : Tower.InFil b x) :
    Tower.InFil (max 1 a + max 1 b - 1) (P.flipHomotopy.s e y x) := by
  intro n hn
  rw [flipHomotopy_s,Tower.Diagonal.eval_conv]
  apply Tower.cuts_eq_zero
  intro p q h
  have : p < a ∨ q < b ∨ p = 0 ∨ q = 0 := by omega
  rcases this with hp|hq|rfl|rfl
  · simp [hy p hp]
  · simp [hx q hq]
  · simp
  · simp

lemma flip_tot_H (h : i+j=k) : P.flip.tot.H h = P.tot.flip.H h := P.flipHomotopy.H_eq h

lemma comm_tot_H (P : Product F F J) (hp : ∀ n, (P.app n).flip = P.app n)
    (h : i+j=k) (x : F.tot.H i) (y : F.tot.H j) :
    P.tot.H h x y = sign (i*j) • P.tot.H (by omega) y x := by
  have f : P.flip = P := Product.ext (funext hp)
  have e := P.flip_tot_H h
  rw [f] at e
  rw [e, Pairing.flip_H_apply]

end Semi.Product
end OAI.NumberTheory.Transcendence.Cx
