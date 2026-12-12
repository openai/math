module

public import OAI.NumberTheory.Transcendence.Geo.Cx.TowerExact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Pairings on towers and their total complexes

A `Tower.Product` is a pairing on towers, homogeneous for horizontal degree.
On total complexes it induces `P.tot`, by convolution
(with the Koszul sign for commuting the left vertical and right horizontal degrees).

`eval_tot` is the component sum formula.
The pairing is filtered for the decreasing filtration by columns.
It preserves associativity and symmetry.
We use the density of single-column sums via the elementary lemma
`Tower.eq_of_entry` in several proofs.

Also: the additive group of `Pairing`s.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {i j k : ℤ}

namespace Pairing

variable {X : Cx} {Y : Cx} {Z : Cx}

instance : Zero (Pairing X Y Z) where
  zero := {
    f _ := 0
    leibniz := by simp }

instance : Add (Pairing X Y Z) where
  add p q := {
    f h := p.f h + q.f h
    leibniz h hi hj hk x y := by
      simp [leibniz _ h hi hj, smul_add]; abel }

instance : Neg (Pairing X Y Z) where
  neg p := {
    f h := -p.f h
    leibniz h hi hj hk x y := by
      simp [leibniz _ h hi hj]; abel }

instance : Sub (Pairing X Y Z) where
  sub p q := {
    f h := p.f h - q.f h
    leibniz h hi hj hk x y := by
      simp [leibniz _ h hi hj, smul_sub]; abel }

instance : SMul ℕ (Pairing X Y Z) where
  smul n p := {
    f h := n • p.f h
    leibniz h hi hj hk x y := by
      simp [leibniz _ h hi hj, smul_add, smul_comm n (sign _)] }

instance : SMul ℤ (Pairing X Y Z) where
  smul n p := {
    f h := n • p.f h
    leibniz h hi hj hk x y := by
      simp [leibniz _ h hi hj, smul_add, smul_comm n (sign _)] }

instance : AddCommGroup (Pairing X Y Z) :=
  Function.Injective.addCommGroup (fun p i j => p.f (show i+j=i+j from rfl))
    (fun _ _ h => ext fun i j k w x y => by
      subst k
      exact DFunLike.congr_fun (DFunLike.congr_fun (congrFun (congrFun h i) j) x) y)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def fAdd (X : Cx) (Y : Cx) (Z : Cx) (h : i+j=k) :
    Pairing X Y Z →+ X.E i →+ Y.E j →+ Z.E k where
  toFun p := p.f h
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma fAdd_apply (h : i+j=k) (p : Pairing X Y Z) :
    fAdd X Y Z h p = p.f h := rfl

variable (p q : Pairing X Y Z) (h : i+j=k)

@[simp] lemma zero_f : (0 : Pairing X Y Z).f h = 0 := rfl
@[simp] lemma add_f : (p+q).f h = p.f h + q.f h := rfl
@[simp] lemma neg_f : (-p).f h = -p.f h := rfl

@[simp] lemma sub_f : (p-q).f h = p.f h - q.f h := rfl
@[simp] lemma nsmul_f (n : ℕ) : (n • p).f h = n • p.f h := rfl
@[simp] lemma zsmul_f (n : ℤ) : (n • p).f h = n • p.f h := rfl

@[simp] lemma zero_H : (0 : Pairing X Y Z).H h = 0 := by
  ext x y
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  simp [hx,hy]

@[simp] lemma add_H : (p+q).H h = p.H h + q.H h := by
  ext x y
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  simp [hx,hy]

def HAdd (X : Cx) (Y : Cx) (Z : Cx) (h : i+j=k) :
    Pairing X Y Z →+ X.H i →+ Y.H j →+ Z.H k where
  toFun p := p.H h
  map_zero' := zero_H _
  map_add' p q := add_H p q h

@[simp] lemma HAdd_apply : HAdd X Y Z h p = p.H h := rfl

@[simp] lemma neg_H : (-p).H h = -p.H h := map_neg (HAdd X Y Z h) p
@[simp] lemma sub_H : (p-q).H h = p.H h - q.H h := map_sub (HAdd X Y Z h) p q
@[simp] lemma nsmul_H (n : ℕ) : (n • p).H h = n • p.H h := map_nsmul (HAdd X Y Z h) n p
@[simp] lemma zsmul_H (n : ℤ) : (n • p).H h = n • p.H h := map_zsmul (HAdd X Y Z h) _ _

end Pairing

namespace Tower

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
  {T : Tower X} {U : Tower Y} {V : Tower Z}
  {X' : ℕ → Cx} {Y' : ℕ → Cx} {Z' : ℕ → Cx}
  {T' : Tower X'} {U' : Tower Y'} {V' : Tower Z'}
  {a b n : ℕ} {R : Type*} [Ring R]

/-! ## Density -/

lemma InFil.zsmul {x : T.tot.E i} (hx : InFil a x) (m : ℤ) : InFil a (m • x) :=
  fun p hp => by rw [map_zsmul, hx p hp, smul_zero]

lemma filtered_induction (n : ℕ) {P : T.tot.E i → Prop}
    (tail : ∀ x, InFil n x → P x) (entry : ∀ p x, P (T.entry p rfl x))
    (add : ∀ x y, P x → P y → P (x+y)) (x : T.tot.E i) : P x := by
  induction n with
  | zero => exact tail x inFil_bot
  | succ n ih =>
    apply ih
    intro y hy
    let z := T.entry n (i := i) rfl (eval n y)
    rw [← sub_add_cancel y z]
    exact add _ _
      (tail _ (inFil_succ.mpr ⟨hy.sub (inFil_entry _ _ _ _), by simp [z]⟩))
      (entry ..)

/-- Check an additive identity on entries, given continuity with a
filtration loss of at most `r`. -/
lemma eq_of_entry {f g : T.tot.E i → U.tot.E j} (r : ℕ)
    (fa : ∀ x y, f (x+y) = f x + f y)
    (ga : ∀ x y, g (x+y) = g x + g y)
    (fc : ∀ n x, InFil (n+r) x → InFil n (f x))
    (gc : ∀ n x, InFil (n+r) x → InFil n (g x))
    (h : ∀ p x, f (T.entry p rfl x) = g (T.entry p rfl x)) :
    ∀ x, f x = g x := by
  intro x
  rw [← sub_eq_zero]
  apply separated 0
  intro n
  rw [zero_add]
  induction x using filtered_induction (n+r) with
  | tail x hx => exact (fc n x hx).sub (gc n x hx)
  | entry => simp [h]
  | add => rw [fa,ga,add_sub_add_comm]; exact InFil.add ‹_› ‹_›

/-! ## Sum over cuts -/

section
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

def cuts (n : ℕ) (f : ∀ a b, a+b=n → A) : A :=
  ∑ a : Fin (n+1), f a.val (n-a.val) (by omega)

lemma cuts_congr {f g : ∀ a b, a+b=n → A} (h : ∀ a b hab, f a b hab = g a b hab) :
    cuts n f = cuts n g :=
  congrArg _ (funext fun a => funext fun b => funext (h a b))

@[simp] lemma map_cuts {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (l : F) (f : ∀ a b, a+b=n → A) :
    l (cuts n f) = cuts n (fun a b h => l (f a b h)) := by
  simp [cuts]

lemma cuts_smul {M : Type*} [DistribSMul M A] (r : M) (f : ∀ a b, a+b=n → A) :
    cuts n (fun a b h => r • f a b h) = r • cuts n f :=
  (map_cuts (DistribSMul.toAddMonoidHom _ r) f).symm

lemma cuts_add (f g : ∀ a b, a+b=n → A) :
    cuts n (fun a b h => f a b h + g a b h) = cuts n f + cuts n g := by
  simp [cuts,Finset.sum_add_distrib]

@[simp] lemma cuts_zero : cuts n (fun _ _ _ => (0 : A)) = 0 := by simp [cuts]

lemma cuts_eq_zero {f : ∀ a b, a+b=n → A} (h : ∀ a b hab, f a b hab = 0) :
    cuts n f = 0 := (cuts_congr h).trans cuts_zero

lemma cuts_single (h : a+b=n) (f : ∀ p q, p+q=n → A)
    (hf : ∀ p q hpq, p ≠ a → q ≠ b → f p q hpq = 0) :
    cuts n f = f a b h := by
  unfold cuts
  rw [Finset.sum_eq_single (⟨a,by omega⟩ : Fin (n+1))]
  · obtain rfl : b = n-a := by omega
    rfl
  · intro p _ hp
    have hpa : p.val ≠ a := fun e => hp (Fin.ext e)
    exact hf _ _ _ hpa (by omega)
  · simp

@[simp] lemma cuts_at_zero (f : ∀ p q, p+q=0 → A) : cuts 0 f = f 0 0 rfl :=
  cuts_single _ _ (by intros; omega)

lemma cuts_succ_left {m : ℕ} (g : m+1=n) (f : ∀ p q, p+q=n → A) :
    cuts n f = f 0 n (by omega) + cuts m (fun p q _ => f (p+1) q (by omega)) := by
  subst n
  unfold cuts
  rw [Fin.sum_univ_succ]
  simp

lemma cuts_succ_right {m : ℕ} (g : m+1=n) (f : ∀ p q, p+q=n → A) :
    cuts n f = cuts m (fun p q _ => f p (q+1) (by omega)) + f n 0 (by omega) := by
  subst n
  unfold cuts
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    simp
    congr 1
    omega
  · simp

end

/-! ## Convolution with horizontal degree loss

We give the calculation for arbitrary pairings supported on a diagonal
(AB-column sum = output column plus a fixed natural number).
This includes the row homotopies needed for Alexander–Whitney later.
-/

variable {s : ℕ} {i' j' k' : ℤ}

structure Diagonal (_ : Tower X) (_ : Tower Y) (_ : Tower Z) (s : ℕ) where
  term {a b n : ℕ} (h : a+b=n+s) : Pairing (X a) (Y b) (Z n)

namespace Diagonal
variable (D : Diagonal T U V s)

def conv (h : i+j-s=k) : T.tot.E i →+ U.tot.E j →+ V.tot.E k :=
  biAdd (fun x y => V.pack fun n =>
    cuts (n+s) fun a b g => sign (vdeg i a * b) •
      (D.term g).f (by vomega) (eval a x) (eval b y))
    (by intros; ext; simp [smul_add, cuts_add])
    (by intros; ext; simp [smul_add, cuts_add])

lemma eval_conv (h : i+j-s=k) (x : T.tot.E i) (y : U.tot.E j) (n : ℕ) :
    eval n (D.conv h x y) =
      cuts (n+s) fun a b g => sign (vdeg i a * b) •
        (D.term g).f (by vomega) (eval a x) (eval b y) := rfl

lemma inFil_conv (h : i+j-s=k) {x : T.tot.E i} {y : U.tot.E j}
    (hx : InFil a x) (hy : InFil b y) :
    InFil (a+b-s) (D.conv h x y) := by
  intro n hn
  rw [eval_conv]
  apply cuts_eq_zero
  intro p q hpq
  obtain h|h := lt_or_ge p a
  · simp [hx p h]
  · simp [hy q (by omega)]

lemma leading (h : i+j-s=k) {x : T.tot.E i} {y : U.tot.E j}
    (hx : InFil a x) (hy : InFil b y) (g : a+b=n+s) :
    eval n (D.conv h x y) =
      sign (vdeg i a * b) • (D.term g).f (by vomega) (eval a x) (eval b y) := by
  rw [eval_conv,cuts_single g]
  intro p q hpq hp hq
  obtain h|h := lt_or_ge p a
  · simp [hx p h]
  · simp [hy q (by omega)]

lemma eval_entry_left (h : i+j-s=k) (g : a+b=n+s) (e : i'=vdeg i a)
    (x : (X a).E i') (y : U.tot.E j) :
    eval n (D.conv h (T.entry a e x) y) =
      sign (i' * b) • (D.term g).f (by vomega) x (eval b y) := by
  rw [eval_conv,cuts_single g]
  · subst i'; simp
  · intro p q hpq hp hq
    simp [hp]

lemma eval_entry_right (h : i+j-s=k) (g : a+b=n+s) (e : j'=vdeg j b)
    (x : T.tot.E i) (y : (Y b).E j') :
    eval n (D.conv h x (U.entry b e y)) =
      sign (vdeg i a * b) • (D.term g).f (by vomega) (eval a x) y := by
  rw [eval_conv,cuts_single g]
  · simp
  · intro p q hpq hp hq
    simp [hq]

lemma conv_entry (h : i+j-s=k) (g : a+b=n+s) (e : i'=vdeg i a) (f : j'=vdeg j b)
    (l : i'+j'=k') (x : (X a).E i') (y : (Y b).E j') :
    D.conv h (T.entry a e x) (U.entry b f y) =
      sign (i' * b) • V.entry n (by vomega) ((D.term g).f l x y) := by
  ext m
  obtain rfl|hne := eq_or_ne m n
  · rw [eval_entry_left D h g]
    simp
  · rw [eval_conv, map_zsmul, eval_entry_ne hne, smul_zero]
    apply cuts_eq_zero
    intro p q hpq
    by_cases hp : p = a
    · simp [show q ≠ b by omega]
    · simp [hp]

lemma ver_conv (h : i+j-s=k) (hi : i+1=i') (hj : j+1=j') (hk : k+1=k')
    (x : T.tot.E i) (y : U.tot.E j) :
    V.ver hk (D.conv h x y) = sign s •
      (D.conv (by omega) (T.ver hi x) y + sign i • D.conv (by omega) x (U.ver hj y)) := by
  ext n
  simp only [map_add, map_zsmul, eval_ver, eval_conv, map_cuts, ← cuts_smul, ← cuts_add]
  apply cuts_congr
  intro a b hab
  rw [Pairing.leibniz _ _ (by vomega : vdeg i a+1=vdeg i' a)
    (by vomega : vdeg j b+1=vdeg j' b)]
  simp only [AddMonoidHom.smul_apply, smul_add, ← mul_smul, ← sign_add]
  congr 2 <;> apply sign_eq_of_even <;> rw [Int.even_iff]
  · rw [show vdeg i' a = vdeg i a + 1 by vomega,add_mul,one_mul]; omega
  · vomega

lemma eval_conv_hor {m : ℕ} (hm : m+1=n+s) (h : i+j-s+1=k) (hi : i+1=i') (hj : j+1=j')
    (x : T.tot.E i) (y : U.tot.E j) :
    eval n ((D.conv (by omega) (T.hor hi x) y : V.tot.E k) +
      sign i • D.conv (by omega) x (U.hor hj y)) =
      cuts m fun a b _ => sign (vdeg i a * b) •
        ((D.term (by omega)).f (by vomega) ((T.d a).f _ (eval a x)) (eval b y) +
          sign a • (D.term (by omega)).f (by vomega) (eval a x) ((U.d b).f _ (eval b y))) := by
  rw [map_add,eval_conv,cuts_succ_left hm,map_zsmul,eval_conv,cuts_succ_right hm]
  simp only [eval_zero_hor,map_zero,AddMonoidHom.zero_apply,smul_zero,zero_add,add_zero,
    ← cuts_smul, ← cuts_add]
  apply cuts_congr
  intro a b hab
  simp only [eval_succ_hor, Pairing.f_reindex_left, Pairing.f_reindex_right, smul_add,
    ← mul_smul, ← sign_add]
  congr 2
  · rw [show vdeg i' (a+1) = vdeg i a by vomega]
  · apply sign_eq_of_even
    rw [Int.even_iff, Nat.cast_succ, mul_add, mul_one]; vomega

lemma eval_hor_conv (h : i+j-s=k) (hk : k+1=k')
    (x : T.tot.E i) (y : U.tot.E j) (n : ℕ) :
    eval (n+1) (V.hor hk (D.conv h x y)) =
      cuts (n+s) fun a b g => sign (vdeg i a * b) •
        (V.d n).f _ ((D.term g).f (by vomega) (eval a x) (eval b y)) := by
  simp only [eval_succ_hor, eval_conv, map_cuts, map_zsmul, ← Cx.Hom.f_reindex, Pairing.reindex_f]


lemma conv_smul_left [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (Z p).Scalar R] [V.IsLinear R]
    (hD : ∀ {a b n} (h : a+b=n+s), (D.term h).LeftLinear R)
    (h : i+j-s=k) (r : R) (x : T.tot.E i) (y : U.tot.E j) :
    D.conv h (r • x) y = r • D.conv h x y := by
  ext n
  rw [eval_smul, eval_conv,eval_conv,← cuts_smul]
  apply cuts_congr
  intros
  rw [eval_smul,hD,smul_comm]

lemma conv_smul_right [∀ p, (Y p).Scalar R] [U.IsLinear R] [∀ p, (Z p).Scalar R] [V.IsLinear R]
    (hD : ∀ {a b n} (h : a+b=n+s), (D.term h).RightLinear R)
    (h : i+j-s=k) (r : R) (x : T.tot.E i) (y : U.tot.E j) :
    D.conv h x (r • y) = r • D.conv h x y := by
  ext n
  rw [eval_smul, eval_conv,eval_conv,← cuts_smul]
  apply cuts_congr
  intros
  rw [eval_smul,hD,smul_comm]

lemma map_conv {D' : Diagonal T' U' V' s} {f : T.Hom T'} {g : U.Hom U'} {l : V.Hom V'}
    (hm : ∀ {a b n} (h : a+b=n+s),
      (D.term h).Maps (D'.term h) (f.app a) (g.app b) (l.app n))
    (h : i+j-s=k) (x : T.tot.E i) (y : U.tot.E j) :
    l.tot.f _ (D.conv h x y) = D'.conv h (f.tot.f _ x) (g.tot.f _ y) := by
  ext n
  rw [Hom.eval_tot, eval_conv,eval_conv,map_cuts]
  apply cuts_congr
  intros
  rw [map_zsmul,hm,Hom.eval_tot,Hom.eval_tot]

end Diagonal

/-! ## Pairings on towers -/

@[ext] structure Product (T : Tower X) (U : Tower Y) (V : Tower Z) where
  app {a b n : ℕ} (h : a+b=n) : Pairing (X a) (Y b) (Z n)
  leibniz {a b n : ℕ} {i j k : ℤ} (h : a+b=n) (g : i+j=k) (x : (X a).E i) (y : (Y b).E j) :
    (V.d n).f k ((app h).f g x y) =
      (app (by omega)).f g ((T.d a).f _ x) y +
        sign a • (app (by omega)).f g x ((U.d b).f _ y)

namespace Product

variable (P : Product T U V)

def diagonal : Diagonal T U V 0 where
  term h := P.app h

@[simp] lemma diagonal_term (h : a+b=n+0) :
    P.diagonal.term h = P.app (n := n) h := rfl

lemma hor_conv (h : i+j-(0:ℕ)=k) (hi : i+1=i') (hj : j+1=j') (hk : k+1=k')
    (x : T.tot.E i) (y : U.tot.E j) :
    V.hor hk (P.diagonal.conv h x y) =
      P.diagonal.conv (by omega) (T.hor hi x) y +
        sign i • P.diagonal.conv (by omega) x (U.hor hj y) := by
  ext n
  cases n with
  | zero => simp [Diagonal.eval_conv]
  | succ n =>
    rw [Diagonal.eval_hor_conv, Diagonal.eval_conv_hor (m := n+0) _ (by omega) (by omega)]
    apply cuts_congr
    intro a b g
    simp only [diagonal_term]
    rw [P.leibniz]

def tot : Pairing T.tot U.tot V.tot where
  f h := P.diagonal.conv (by omega)
  leibniz h hi hj hk x y := by
    simp only [tot_d, AddMonoidHom.add_apply, map_add, smul_add]
    rw [P.hor_conv _ hi hj, Diagonal.ver_conv _ _ hi hj, Nat.cast_zero, sign_zero, one_smul]
    abel

lemma eval_tot (h : i+j=k) (x : T.tot.E i) (y : U.tot.E j) (n : ℕ) :
    eval n (P.tot.f h x y) =
      cuts n fun a b g => sign (vdeg i a * b) •
        (P.app g).f (by vomega) (eval a x) (eval b y) := rfl

lemma inFil_tot (h : i+j=k) {x : T.tot.E i} {y : U.tot.E j}
    (hx : InFil a x) (hy : InFil b y) :
    InFil (a+b) (P.tot.f h x y) := P.diagonal.inFil_conv (by omega) hx hy

lemma inFil_tot_left (h : i+j=k) {x : T.tot.E i} (hx : InFil a x) (y : U.tot.E j) :
    InFil a (P.tot.f h x y) := P.inFil_tot h hx inFil_bot

lemma inFil_tot_right (h : i+j=k) (x : T.tot.E i) {y : U.tot.E j} (hy : InFil b y) :
    InFil b (P.tot.f h x y) := (P.inFil_tot h inFil_bot hy).mono (by omega)

lemma leading (h : i+j=k) {x : T.tot.E i} {y : U.tot.E j}
    (hx : InFil a x) (hy : InFil b y) (g : a+b=n) :
    eval n (P.tot.f h x y) =
      sign (vdeg i a * b) • (P.app g).f (by vomega) (eval a x) (eval b y) :=
  P.diagonal.leading (by omega) hx hy g

lemma eval_entry_left (h : i+j=k) (g : a+b=n) (e : i'=vdeg i a)
    (x : (X a).E i') (y : U.tot.E j) :
    eval n (P.tot.f h (T.entry a e x) y) =
      sign (i' * b) • (P.app g).f (by vomega) x (eval b y) :=
  P.diagonal.eval_entry_left (by omega) g e x y

lemma eval_entry_right (h : i+j=k) (g : a+b=n) (e : j'=vdeg j b)
    (x : T.tot.E i) (y : (Y b).E j') :
    eval n (P.tot.f h x (U.entry b e y)) =
      sign (vdeg i a * b) • (P.app g).f (by vomega) (eval a x) y :=
  P.diagonal.eval_entry_right (by omega) g e x y

lemma tot_entry (h : i+j=k) (g : a+b=n) (e : i'=vdeg i a) (f : j'=vdeg j b)
    (l : i'+j'=k') (x : (X a).E i') (y : (Y b).E j') :
    P.tot.f h (T.entry a e x) (U.entry b f y) =
      sign (i' * b) • V.entry n (by vomega) ((P.app g).f l x y) :=
  P.diagonal.conv_entry (by omega) g e f l x y

lemma maps_π :
    P.tot.Maps (P.app (zero_add 0)) T.π U.π V.π := by
  intro i j k h x y
  simp [eval_tot]

lemma maps_aug {A : Cx} {B : Cx} {C : Cx} (p : Pairing A B C)
    {a : A ⟶ₖ X 0} {b : B ⟶ₖ Y 0} {c : C ⟶ₖ Z 0}
    (wa : (T.d 0).comp a = 0) (wb : (U.d 0).comp b = 0) (wc : (V.d 0).comp c = 0)
    (hp : p.Maps (P.app (zero_add 0)) a b c) :
    p.Maps P.tot (T.aug a wa) (U.aug b wb) (V.aug c wc) := by
  intro i j k h x y
  rw [aug_f_apply,aug_f_apply,aug_f_apply,P.tot_entry _ (zero_add 0) _ _ h,hp]
  simp

def Maps (Q : Product T' U' V') (f : T.Hom T') (g : U.Hom U') (l : V.Hom V') : Prop :=
  ∀ ⦃a b n⦄ (h : a+b=n), (P.app h).Maps (Q.app h) (f.app a) (g.app b) (l.app n)

def LeftLinear (R : Type*) [Ring R] [∀ a, (X a).Scalar R] [∀ n, (Z n).Scalar R] : Prop :=
  ∀ ⦃a b n⦄ (h : a+b=n), (P.app h).LeftLinear R

def RightLinear (R : Type*) [Ring R] [∀ b, (Y b).Scalar R] [∀ n, (Z n).Scalar R] : Prop :=
  ∀ ⦃a b n⦄ (h : a+b=n), (P.app h).RightLinear R

def Bilinear (R : Type*) [Ring R] [∀ a, (X a).Scalar R] [∀ b, (Y b).Scalar R]
    [∀ n, (Z n).Scalar R] : Prop :=
  ∀ ⦃a b n⦄ (h : a+b=n), (P.app h).Bilinear R

variable {P}

lemma Maps.tot {Q : Product T' U' V'} {f : T.Hom T'} {g : U.Hom U'} {l : V.Hom V'}
    (hm : P.Maps Q f g l) : P.tot.Maps Q.tot f.tot g.tot l.tot := by
  intro i j k h x y
  exact P.diagonal.map_conv (D' := Q.diagonal) @hm (by omega) x y

section
variable [∀ n, (Z n).Scalar R] [V.IsLinear R]

lemma LeftLinear.tot [∀ a, (X a).Scalar R] [T.IsLinear R] (hp : P.LeftLinear R) :
    P.tot.LeftLinear R := by
  intro i j k h r x y
  exact P.diagonal.conv_smul_left @hp (by omega) r x y

lemma RightLinear.tot [∀ b, (Y b).Scalar R] [U.IsLinear R] (hp : P.RightLinear R) :
    P.tot.RightLinear R := by
  intro i j k h r x y
  exact P.diagonal.conv_smul_right @hp (by omega) r x y

lemma Bilinear.tot [∀ a, (X a).Scalar R] [T.IsLinear R] [∀ b, (Y b).Scalar R] [U.IsLinear R]
    (hp : P.Bilinear R) : P.tot.Bilinear R := by
  constructor
  · apply LeftLinear.tot
    intro a b n h
    exact (hp h).left
  · apply RightLinear.tot
    intro a b n h
    exact (hp h).right

end

/-! ## Associativity -/

def Assoc (P : Product T U V) (Q : Product V T' V') (S : Product U T' U') (W : Product T U' V') :
    Prop :=
  ∀ ⦃a b c d e n : ℕ⦄ (h : a+b=d) (g : b+c=e) (t : d+c=n),
    (P.app h).Assoc (Q.app t) (S.app g) (W.app (by omega))

lemma Assoc.tot {Q : Product V T' V'} {S : Product U T' U'} {W : Product T U' V'}
    (hp : P.Assoc Q S W) : P.tot.Assoc Q.tot S.tot W.tot := by
  intro i j k d e l h g t x y
  apply eq_of_entry 0 (by simp) (by simp)
  · exact fun _ _ hz => Q.inFil_tot_right _ _ hz
  · exact fun _ _ hz => W.inFil_tot_right _ _ (S.inFil_tot_right _ _ hz)
  intro c z
  revert y
  apply eq_of_entry 0 (by simp) (by simp)
  · exact fun _ _ hy => Q.inFil_tot_left _ (P.inFil_tot_right _ _ hy) _
  · exact fun _ _ hy => W.inFil_tot_right _ _ (S.inFil_tot_left _ hy _)
  intro b y
  revert x
  apply eq_of_entry 0 (by simp) (by simp)
  · exact fun _ _ hx => Q.inFil_tot_left _ (P.inFil_tot_left _ hx _) _
  · exact fun _ _ hx => W.inFil_tot_left _ hx _
  intro a x
  rw [P.tot_entry _ rfl _ _ rfl, S.tot_entry _ rfl _ _ rfl, map_zsmul,
    AddMonoidHom.smul_apply, map_zsmul, Q.tot_entry _ (add_assoc a b c) _ _ (add_assoc ..),
    W.tot_entry _ rfl _ _ rfl]
  rw [hp rfl rfl (add_assoc a b c) rfl rfl (add_assoc ..)]
  simp only [← mul_smul, ← sign_add]
  congr 2
  push_cast
  ring

/-! ## Symmetry -/

def flip (P : Product T U V) : Product U T V where
  app {a b n} h := sign ((a:ℤ)*b) • (P.app (by omega)).flip
  leibniz h g y x := by
    simp only [Pairing.zsmul_f, AddMonoidHom.smul_apply, Pairing.flip_f_apply, map_zsmul]
    rw [P.leibniz,smul_add, smul_add]
    refine (add_comm ..).trans ?_
    simp only [← mul_smul, ← sign_add]
    congr 2 <;> apply sign_eq_of_even <;>
      rw [Int.even_iff] <;> push_cast <;> ring_nf <;> omega

variable (P)

@[simp] lemma flip_app (h : a+b=n) :
    P.flip.app h = sign ((a:ℤ)*b) • (P.app (by omega)).flip := rfl

@[simp] lemma flip_flip : P.flip.flip = P := by
  ext a b n e i j
  simp [mul_comm (b:ℤ) a,mul_comm j i, smul_comm (sign (i*j)) (sign ((a:ℤ)*b))]

@[simp] lemma tot_flip : P.flip.tot = P.tot.flip := by
  apply Pairing.ext
  intro i j k h y x
  rw [Pairing.flip_f_apply]
  revert x
  apply eq_of_entry 0 (by simp) (by simp [smul_add])
  · exact fun _ _ hx => P.flip.inFil_tot_right _ _ hx
  · exact fun _ _ hx => (P.inFil_tot_left _ hx _).zsmul _
  intro b x
  revert y
  apply eq_of_entry 0 (by simp) (by simp [smul_add])
  · exact fun _ _ hy => P.flip.inFil_tot_left _ hy _
  · exact fun _ _ hy => (P.inFil_tot_right _ _ hy).zsmul _
  intro a y
  rw [P.flip.tot_entry _ rfl _ _ rfl, P.tot_entry _ (add_comm b a) _ _ (add_comm ..)]
  simp only [flip_app, Pairing.zsmul_f, AddMonoidHom.smul_apply, Pairing.flip_f_apply,
    map_zsmul, ← mul_smul, ← sign_add]
  congr 1
  apply sign_eq_of_even
  rw [Int.even_iff]
  unfold vdeg
  ring_nf
  omega

/-! ## Unit -/

lemma left_unit (P : Product T U U) (e : (X 0).E 0)
    (h : ∀ b j (y : (Y b).E j), (P.app (zero_add b)).f (zero_add j) e y = y)
    (y : U.tot.E j) :
    P.tot.f (zero_add j) (T.entry 0 (by vomega) e) y = y := by
  ext n
  rw [eval_entry_left _ _ (zero_add n)]
  simp [h]

lemma right_unit (P : Product T U T) (e : (Y 0).E 0)
    (h : ∀ a i (x : (X a).E i), (P.app (add_zero a)).f (add_zero i) x e = x)
    (x : T.tot.E i) :
    P.tot.f (add_zero i) x (U.entry 0 (by vomega) e) = x := by
  ext n
  rw [eval_entry_right _ _ (add_zero n)]
  simp [h]

end Product

lemma cycle_entry_zero (T : Tower X) {x : (X 0).E i} (hx : (X 0).Cycle x)
    (hd : (T.d 0).f i x = 0) :
    T.tot.Cycle (T.entry 0 (by vomega : i = vdeg i 0) x) := by
  simp [Cycle,d_entry,hd,hx.d_zero]

end Tower
end OAI.NumberTheory.Transcendence.Cx
