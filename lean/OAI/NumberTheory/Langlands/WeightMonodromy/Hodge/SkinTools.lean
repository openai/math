module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Skins
public import OAI.ArithmeticGeometry.Langlands.Word.More
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Prefixing and suffixing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open ArithmeticGeometry.Langlands

open Matrix Function

variable {p : ℕ} [Fact p.Prime]
variable {I K L : Type} {k b : ℕ}

abbrev Canister (p : ℕ) [Fact p.Prime] (I : Type) (b : ℕ) := I → ReelDigit p b

/-- Apply an integral matrix, coefficient by coefficient on the words. -/
def whirl [Fintype K] (M : Matrix I K ℤ_[p]) :
    Canister p K b →+ Canister p I b where
  toFun x := (M.map (spool b)) *ᵥ x
  map_add' _ _ := mulVec_add _ _ _
  map_zero' := mulVec_zero _

lemma spool_surjective : Surjective (spool b (p := p)) := Word.mk_surjective

@[simp] lemma reduce_spool (h : k ≤ b) (a : ℤ_[p]) :
    Word.reduce h (spool b a) = spool k a :=
  Word.reduce_mk h a

lemma whirl_apply [Fintype K] (M : Matrix I K ℤ_[p]) (x : Canister p K b) (i) :
    whirl M x i = ∑ j, spool b (M i j) * x j := rfl

lemma whirl_mul [Fintype K] [Fintype L] (M : Matrix I K ℤ_[p]) (N : Matrix K L ℤ_[p])
    (x : Canister p L b) :
    whirl (M * N) x = whirl M (whirl N x) := by
  simp only [whirl, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.map_mul, mulVec_mulVec]

lemma whirl_one [Fintype I] [DecidableEq I] (x : Canister p I b) : whirl 1 x = x := by
  change Matrix.map 1 (spool b) *ᵥ x = x
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

lemma whirl_single [Fintype K] [DecidableEq K] (M : Matrix I K ℤ_[p]) (j : K)
    (x : ReelDigit p b) (i) :
    whirl M (Pi.single j x) i = spool b (M i j) * x := by
  change (M.map (spool b) *ᵥ Pi.single j x) i = _
  rw [mulVec_single]
  rfl

lemma trim_apply (h : k ≤ b) (x : Canister p I b) (i) :
    trim h x i = Word.reduce h (x i) := rfl

lemma trim_surjective (h : k ≤ b) : Surjective (trim h (p := p) (I := I)) := by
  intro y
  choose x hx using fun i => Word.reduce_surjective h (y i)
  exact ⟨x, funext hx⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma trim_whirl [Fintype K] (M : Matrix I K ℤ_[p]) (x : Canister p K b) (h : k ≤ b) :
    trim h (whirl M x) = whirl M (trim h x) := by
  funext i
  simp only [trim_apply, whirl_apply, map_sum, map_mul, reduce_spool]

/-- Embed as a suffix. -/
def trailing (h : k ≤ b) : Canister p I k →+ Canister p I b where
  toFun x i := Word.incl h (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma trailing_apply (h : k ≤ b) (x : Canister p I k) (i) :
    trailing h x i = Word.incl h (x i) := rfl

lemma trailing_injective (h : k ≤ b) : Injective (trailing h (p := p) (I := I)) :=
  fun _ _ e => funext fun i => Word.incl_injective h (congrFun e i)

set_option backward.isDefEq.respectTransparency.types false in
lemma whirl_trailing [Fintype K] (M : Matrix I K ℤ_[p]) (x : Canister p K k) (h : k ≤ b) :
    whirl M (trailing h x) = trailing h (whirl M x) := by
  funext i
  simp only [trailing_apply, whirl_apply, map_sum, Word.mul_incl, reduce_spool]

lemma exact_trailing_trim (h : k ≤ b) :
    Exact (trailing (Nat.sub_le b k) (p := p) (I := I)) (trim h) := by
  let e := Word.exact_incl_reduce (K := ℚ_[p]) (Nat.sub_le b k) h (by omega)
  intro x
  constructor
  · intro he
    choose y hy using fun i => (e (x i)).mp (congrFun he i)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun i => (e _).mpr ⟨y i, rfl⟩

lemma trim_trailing (h : k ≤ b) (y : Canister p I (b-k)) :
    trim h (trailing (Nat.sub_le b k) y) = 0 :=
  (exact_trailing_trim h _).mpr ⟨_, rfl⟩

/-- A section for the prefix map. -/
structure Pattern (p : ℕ) [Fact p.Prime] (I : Type) (b k : ℕ) where
  le : k ≤ b
  put : Canister p I k → Canister p I b
  recover (u) : trim le (put u) = u

namespace Pattern

def arbitrary (h : k ≤ b) : Pattern p I b k where
  le := h
  put := surjInv (trim_surjective h)
  recover := surjInv_eq _

variable (P : Pattern p I b k)

/-- The suffix is what is left after subtracting the section. -/
def tail (x : Canister p I b) : Canister p I (b-k) :=
  ((exact_trailing_trim P.le (x - P.put (trim P.le x))).mp
    (by rw [map_sub, P.recover, sub_self])).choose

lemma trailing_tail (x) :
    trailing (Nat.sub_le b k) (P.tail x) = x - P.put (trim P.le x) :=
  ((exact_trailing_trim P.le _).mp (by rw [map_sub, P.recover, sub_self])).choose_spec

lemma tail_trail (x y) :
    P.tail (x + trailing (Nat.sub_le b k) y) = P.tail x + y := by
  apply trailing_injective (Nat.sub_le b k)
  rw [P.trailing_tail, map_add, trim_trailing, add_zero, map_add, P.trailing_tail,
    add_sub_right_comm]

lemma tail_sub_of_trim_eq (x x' : Canister p I b)
    (h : trim P.le x = trim P.le x') :
    trailing (Nat.sub_le b k) (P.tail x - P.tail x') = x - x' := by
  rw [map_sub, P.trailing_tail, P.trailing_tail, h, sub_sub_sub_cancel_right]

def equiv : Canister p I b ≃ Canister p I k × Canister p I (b-k) where
  toFun x := (trim P.le x, P.tail x)
  invFun y := trailing (Nat.sub_le b k) y.2 + P.put y.1
  left_inv x := by simp only [P.trailing_tail, sub_add_cancel]
  right_inv y := by
    simp only [map_add, trim_trailing, P.recover, zero_add, Prod.ext_iff, true_and]
    apply trailing_injective (Nat.sub_le b k)
    rw [P.trailing_tail, map_add, trim_trailing, P.recover, zero_add, add_sub_cancel_right]

lemma tailWhirl_sub [Fintype I] (Q : Pattern p K b k) (M : Matrix K I ℤ_[p])
    (x x' : Canister p I b) (h : trim P.le x = trim P.le x') :
    Q.tail (whirl M x) - Q.tail (whirl M x') =
    whirl M (P.tail x) - whirl M (P.tail x') := by
  apply trailing_injective (Nat.sub_le b k)
  rw [Q.tail_sub_of_trim_eq _ _ (by rw [trim_whirl, trim_whirl, h]),
    ← map_sub, ← map_sub, ← whirl_trailing, P.tail_sub_of_trim_eq _ _ h]

end Pattern

/- Carry differences occur when taking the suffix of two points related by
translation along a prompt column. -/
namespace Blocks.Fill

variable {B : Blocks p} {s : Stage} (x : B.Fill s k) {k' : ℕ} (y : B.Fill s k')

def pattern : Pattern p B.Y s.b k := ⟨x.le, x.put, x.trim_put⟩

lemma trailing_tail_sub_mem (M : Matrix B.Y B.Y ℤ_[p])
    (v v' : B.Letter s.b) (u u' : B.Letter k)
    (h : v - v' = whirl M (x.put u - x.put u')) :
    trailing (Nat.sub_le s.b k') (y.pattern.tail v - y.pattern.tail v') ∈ x.carries y M := by
  refine ⟨trim_trailing _ _, u, u', trim y.le v, trim y.le v', ?_⟩
  rw [map_sub, Pattern.trailing_tail, Pattern.trailing_tail, sub_sub_sub_comm, h]
  rfl

lemma defect_mem (u v : B.Letter k) :
    x.put (u+v) - x.put u - x.put v ∈ x.carries x 1 := by
  refine ⟨?_, u+v, u, v, 0, ?_⟩
  · simp only [map_sub, trim_put, add_sub_cancel_left, sub_self]
  rw [x.put_zero, sub_zero]
  exact congrArg (· - x.put v) (whirl_one _).symm

end Blocks.Fill
lemma exists_coord {X A Q : Type} [AddCommGroup X] [AddCommGroup A] [AddCommGroup Q]
    (i : A →+ X) (π : A →+ Q) (h : ∀ a, i a = 0 → π a = 0) :
    ∃ f : X → Q, ∀ x a, f (x + i a) = f x + π a := by
  let S (x : X) := {y | ∃ a, y + i a = x}
  have hn (x) : (S x).Nonempty := ⟨x, 0, by rw [map_zero, add_zero]⟩
  let r := fun x => Classical.epsilon (· ∈ S x)
  choose g hg using show ∀ x, ∃ a, r x + i a = x from fun x => Classical.epsilon_spec (hn x)
  refine ⟨π ∘ g, fun x a => ?_⟩
  have hS : S (x + i a) = S x := by
    ext y
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b-a, by rw [map_sub, ← add_sub_assoc, hb, add_sub_cancel_right]⟩
    · rintro ⟨b, hb⟩
      exact ⟨b+a, by rw [map_add, ← add_assoc, hb]⟩
  have hr : r (x + i a) = r x := by dsimp [r]; rw [hS]
  rw [Function.comp_apply, Function.comp_apply, ← map_add, ← sub_eq_zero, ← map_sub]
  apply h
  rw [map_sub, sub_eq_zero, map_add]
  apply add_left_cancel (a := r (x + i a))
  rw [hg, hr, ← add_assoc, hg]

namespace Blocks

variable {B : Blocks p} {s : Stage} {ε : ℝ} (t : B.Skins s ε)

lemma Skins.fob_exists :
    ∃ f : Canister p B.X s.b → Canister p B.X s.kx,
      ∀ x z, f (x + whirl t.α z) = f x + trim t.x.le z := by
  refine exists_coord _ _ fun z hz => ?_
  have : whirl (t.β * t.α) z = 0 := by rw [whirl_mul, hz, map_zero]
  rw [t.coeff, ← Nat.cast_pow] at this
  change Matrix.map (↑(p^t.d) : Matrix B.X B.X _) (spool s.b) *ᵥ z = 0 at this
  rw [Matrix.map_natCast (map_zero _), map_natCast, Nat.cast_pow] at this
  funext i
  apply (Word.reduce_eq_zero_iff_pow_mul_eq_zero t.x.le).2
  rw [resChar_padic]
  have hlow := t.low
  rw [show s.b - s.kx = s.b - s.kx - t.d + t.d by omega, pow_add, mul_assoc]
  have hz' := congrFun this i
  rw [mulVec_diagonal, Pi.zero_apply] at hz'
  rw [hz', mul_zero]

/-- Coordinates adapted to the low axes. Neither additivity nor compatibility
with the usual prefix map on X is needed. -/
def Skins.fob := t.fob_exists.choose

lemma Skins.fob_shift (x z) : t.fob (x + whirl t.α z) = t.fob x + trim t.x.le z :=
  t.fob_exists.choose_spec x z

variable {j : Fin B.r} (r : B.Helper j) (l : B.Low j)

lemma unit_of_close {q : ℤ_[p]} (h : (p : ℤ_[p]) ∣ q - 1) : IsUnit q := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self q).resolve_right fun hq => ?_
  apply (PadicInt.irreducible_p (p := p)).not_isUnit
  rw [isUnit_iff_dvd_one]
  rw [← neg_sub, isUnit_iff_dvd_one] at hq
  exact h.trans (neg_dvd.mp hq)

lemma Helper.isUnit (k : ℕ) (u : B.Y) : IsUnit (spool k (r.a u (j,u))) :=
  (unit_of_close (by simpa using r.close u (j,u))).map (spool k)

lemma Low.isUnit (k : ℕ) (u : B.Y) : IsUnit (spool k (l.c (j,u) u)) :=
  (unit_of_close (by simpa using l.close (j,u) u)).map (spool k)

/-- Row coefficients on the suffix stripe. -/
def Helper.row (k) (u : B.Y) (v : B.X) : ReelDigit p k := spool k (r.a u v)

/-- Column coefficients on the low stripe. -/
def Low.col (k) (u : B.Y) (v : B.X) : ReelDigit p k := spool k (l.c v u)

lemma Helper.onto (u : B.Y) (a : ReelDigit p k) :
    ∃ d, whirl r.a d u = a := by
  refine ⟨Pi.single (j,u) (Ring.inverse (spool k (r.a u (j,u))) * a), ?_⟩
  rw [whirl_single, ← mul_assoc, Ring.mul_inverse_cancel _ (r.isUnit k u), one_mul]

/-- Project onto the current column after reading its pivot coordinate. -/
def Low.proj (k) (u : B.Y) : Canister p B.X k →+ ReelDigit p k where
  toFun z := Ring.inverse (l.col k u (j,u)) * z (j,u)
  map_zero' := mul_zero _
  map_add' _ _ := mul_add ..

lemma Low.proj_smul_col (u : B.Y) (a : ReelDigit p k) :
    l.proj k u (a • l.col k u) = a := by
  change Ring.inverse _ * (a * l.col k u (j,u)) = a
  rw [mul_comm a, ← mul_assoc, col, Ring.inverse_mul_cancel _ (l.isUnit k u), one_mul]

/-- A scalar coupon's shift on X; the section acts on all s entries of the block. -/
def Low.shift (u : B.Y) (a : ReelDigit p s.kx) : Canister p B.X s.b :=
  whirl (t.α * l.c) (t.x.put (Pi.single u a))

lemma Low.shift_zero (u) : l.shift t u 0 = 0 := by
  rw [shift, Pi.single_zero, t.x.put_zero, map_zero]

lemma Low.fob_shift (u a x) :
    t.fob (x + l.shift t u a) = t.fob x + a • l.col s.kx u := by
  rw [Low.shift, whirl_mul, Skins.fob_shift, trim_whirl, t.x.trim_put]
  congr 1
  funext v
  rw [whirl_single]
  exact mul_comm ..

lemma Low.proj_fob_shift (u a x) :
    l.proj s.kx u (t.fob (x + l.shift t u a)) = l.proj s.kx u (t.fob x) + a := by
  rw [l.fob_shift, map_add, l.proj_smul_col]

lemma Low.row_shift (u a) (m : Matrix B.Y B.X ℤ_[p]) :
    whirl m (l.shift t u a) = whirl (m * t.α * l.c) (t.x.put (Pi.single u a)) := by
  rw [Matrix.mul_assoc, whirl_mul]
  rfl

/-- Suffix scalar read by a helper. -/
def Helper.value (u : B.Y) (x : Canister p B.X s.b) : ReelDigit p (s.b - s.kx) :=
  t.x.pattern.tail (whirl r.a x) u

lemma Helper.value_trailing (u x d) :
    r.value t u (x + trailing (Nat.sub_le s.b s.kx) d) =
    r.value t u x + whirl r.a d u := by
  unfold value
  rw [map_add, whirl_trailing, Pattern.tail_trail]
  rfl

lemma Helper.value_sub (u) (P : Pattern p B.X s.b s.kx)
    (x x') (h : trim P.le x = trim P.le x') :
    r.value t u x - r.value t u x' =
    (r.row _ u) ⬝ᵥ P.tail x - (r.row _ u) ⬝ᵥ P.tail x' :=
  congrFun (P.tailWhirl_sub _ _ _ _ h) u

lemma Low.mixed_carry {k : ℕ} (P : B.Fill s k)
    (u a a') (m : Matrix B.Y B.X ℤ_[p])
    (x x' y) (h : x - x' = l.shift t u a - l.shift t u a') :
    trailing (Nat.sub_le s.b k)
      (P.pattern.tail (y + whirl m x) - P.pattern.tail (y + whirl m x')) ∈
        t.x.carries P (m * t.α * l.c) := by
  apply Fill.trailing_tail_sub_mem _ _ _ _ _ (Pi.single u a) (Pi.single u a')
  rw [add_sub_add_left_eq_sub, ← map_sub, h, map_sub, Low.row_shift, Low.row_shift, map_sub]

end Blocks
lemma reelIdeal :
    Word.ideal ℚ_[p] b = RingHom.ker (PadicInt.toZModPow b (p := p)) := by
  rw [Word.ideal, resChar_padic, PadicInt.ker_toZModPow]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Convert to the chip's scalar alphabet. -/
def reelMod : ReelDigit p b ≃+* ZMod (p^b) :=
  (Ideal.quotEquivOfEq (reelIdeal (p := p) (b := b))).trans
    (RingHom.quotientKerEquivOfSurjective (f := PadicInt.toZModPow b (p := p)) (fun n =>
      ⟨n.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩))

lemma reelMod_spool (x : ℤ_[p]) : reelMod (spool b x) = PadicInt.toZModPow b x :=
  rfl

lemma reelCard : Nat.card (ReelDigit p b) = p^b := by
  rw [Nat.card_congr reelMod.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

lemma reelCost : Real.log (Nat.card (ReelDigit p b)) = b * Real.log p := by
  rw [reelCard, Nat.cast_pow, Real.log_pow]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
