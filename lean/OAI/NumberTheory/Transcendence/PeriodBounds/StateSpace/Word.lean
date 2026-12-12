module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Chart
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Region

/-!
# Cyclic groups for digit bands

A scalar band at arbitrary positions has a label group `Word`; a ribbon of bands on
several wires has a label group `Labels` (vectors). The first part (`DigitRing`, positions
from 0) modifies OAI.NumberTheory.Transcendence.Schanuel.Digit.Bits for general base.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

local notation "b₀" => Digit.val

section digits
variable [Digit]

abbrev DigitRing (n : ℕ) := ZMod (b₀^n)

namespace DigitRing

variable {n m : ℕ}

def frac (x : DigitRing n) : ℝ := x.val / (↑b₀:ℝ)^n

lemma frac_nonneg (x : DigitRing n) : 0 ≤ x.frac := by unfold frac; positivity

lemma frac_lt_one (x : DigitRing n) : x.frac < 1 :=
  (div_lt_one (by have := Digit.prime.pos; positivity)).2 (by exact_mod_cast ZMod.val_lt x)

lemma frac_mem (x : DigitRing n) : x.frac ∈ Set.Ico (0:ℝ) 1 :=
  ⟨frac_nonneg x, frac_lt_one x⟩

@[simp] lemma frac_zero : (0 : DigitRing n).frac = 0 := by simp [frac]

/-- The carry is 0 or 1. -/
lemma val_carry (x y : DigitRing n) :
    (x + y).val = x.val + y.val ∨ (x + y).val + b₀^n = x.val + y.val := by
  rcases lt_or_ge (x.val + y.val) (b₀^n) with h | h
  · exact .inl (ZMod.val_add_of_lt h)
  · right; rw [ZMod.val_add_of_le h, Nat.sub_add_cancel h]

lemma frac_add (x y : DigitRing n) :
    (x + y).frac = x.frac + y.frac ∨ (x + y).frac + 1 = x.frac + y.frac := by
  simp only [frac, ← add_div]
  rcases val_carry x y with h | h
  · exact .inl (by rw [h, Nat.cast_add])
  right
  rw [div_add_one (by have := Digit.prime.pos; positivity)]
  congr 1
  exact_mod_cast h

lemma width_eq : width (DigitRing n) = n * Real.log b₀ := by
  simp [width, DigitRing, Real.log_pow]

/-- Quotient by the high digits. -/
def low (h : m ≤ n) : DigitRing n →+* DigitRing m :=
  ZMod.castHom (pow_dvd_pow _ h) _

lemma low_apply (h : m ≤ n) (x : DigitRing n) : low h x = (x.val : DigitRing m) :=
  ZMod.cast_eq_val x

lemma low_val (h : m ≤ n) (x : DigitRing n) : (low h x).val = x.val % b₀^m := by
  rw [low_apply, ZMod.val_natCast]

@[simp] lemma low_self (x : DigitRing n) : low (le_refl n) x = x := by simp [low_apply]

@[simp] lemma low_comp {p} (h₁ : m ≤ n) (h₂ : p ≤ m) (x : DigitRing n) :
    low h₂ (low h₁ x) = low (h₂.trans h₁) x := by
  rw [low_apply h₁, map_natCast, low_apply]

/-- Embed as high digits. -/
def high (h : m ≤ n) : DigitRing m →+ DigitRing n where
  toFun x := ↑(b₀^(n-m)*x.val)
  map_zero' := by simp
  map_add' x y := by
    rcases val_carry x y with h' | h'
    · rw [h', mul_add, Nat.cast_add]
    rw [← Nat.cast_add, ← mul_add, ← h', mul_add, ← pow_add,
      Nat.sub_add_cancel h, Nat.cast_add, ZMod.natCast_self (b₀ ^ n), add_zero]

lemma high_apply (h : m ≤ n) (x : DigitRing m) :
    high h x = ↑(b₀^(n-m)*x.val) := rfl

lemma high_val (h : m ≤ n) (x : DigitRing m) :
    (high h x).val = b₀^(n-m)*x.val :=
  ZMod.val_natCast_of_lt (calc
    _ < b₀^(n-m)*b₀^m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by have := Digit.prime.pos; positivity)
    _ = b₀^n := by rw [← pow_add, Nat.sub_add_cancel h])

@[simp] lemma high_self (x : DigitRing n) : high (le_refl n) x = x := by simp [high_apply]

@[simp] lemma high_comp {p} (h₁ : m ≤ n) (h₂ : p ≤ m) (x : DigitRing p) :
    high h₁ (high h₂ x) = high (h₂.trans h₁) x := by
  rw [high_apply h₁, high_val, ← mul_assoc, ← pow_add,
    show n-m + (m-p) = n-p by omega, high_apply]

lemma frac_high (h : m ≤ n) (x : DigitRing m) : (high h x).frac = x.frac := by
  unfold frac
  rw [high_val, Nat.cast_mul, Nat.cast_pow, pow_sub₀ (↑b₀:ℝ) (by have := Digit.prime.pos; positivity) h]
  have := Digit.prime.pos
  field_simp

lemma high_intCast (h : m ≤ n) (z : ℤ) :
    high h z = (↑b₀: DigitRing n)^(n-m) * (z: DigitRing n) := by
  suffices high h 1 = (↑b₀: DigitRing n)^(n-m) by
    rw [← zsmul_one, map_zsmul, this, zsmul_eq_mul, mul_comm]
  rcases m with _ | m
  · rw [Nat.sub_zero, high_apply]
    have : (↑b₀: DigitRing n)^n = 0 := by exact_mod_cast ZMod.natCast_self (b₀^n)
    simp [this]
  · rw [high_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (one_lt_pow₀ Digit.prime.one_lt (by omega))]
    simp

/-- Extract m digits starting at exponent a (truncate above if necessary). Does not
in general preserve addition, due to carry. -/
def cut (a m : ℕ) (x : DigitRing n) : DigitRing m := ↑(x.val / b₀^a)

/-- Insert digits starting at exponent a. -/
def place (a n : ℕ) (x : DigitRing m) : DigitRing n := ↑(b₀^a*x.val)

lemma cut_val (a m : ℕ) (x : DigitRing n) :
    (cut a m x).val = x.val / b₀^a % b₀^m :=
  ZMod.val_natCast ..

lemma cut_top_val {a} (h : n ≤ a+m) (x : DigitRing n) :
    (cut a m x).val = x.val / b₀^a :=
  ZMod.val_natCast_of_lt (by
    rw [Nat.div_lt_iff_lt_mul (by have := Digit.prime.pos; positivity), ← pow_add]
    exact (ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by have := Digit.prime.pos; positivity) (by omega)))

lemma cut_zero_eq_low (h : m ≤ n) (x : DigitRing n) :
    cut 0 m x = low h x := by simp [cut, low_apply]

@[simp] lemma cut_zero (a : ℕ) : cut a m (0 : DigitRing n) = 0 := by simp [cut]
@[simp] lemma cut_self (x : DigitRing n) : cut 0 n x = x := by simp [cut]
@[simp] lemma place_zero (a : ℕ) : place a m (0 : DigitRing n) = 0 := by simp [place]
@[simp] lemma place_self (x : DigitRing n) : place 0 n x = x := by simp [place]

lemma cut_cut (a b : ℕ) (x : DigitRing n) {p} (h : b + p ≤ m) :
    cut b p (cut a m x) = cut (a+b) p x := by
  apply ZMod.val_injective
  rw [cut_val, cut_val, cut_val, pow_add, ← Nat.div_div_eq_div_mul,
    show b₀^m = b₀^b*b₀^(m-b) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]

lemma place_val {a : ℕ} (h : a + m ≤ n) (x : DigitRing m) :
    (place a n x).val = b₀^a*x.val :=
  ZMod.val_natCast_of_lt (calc
    _ < b₀^a*b₀^m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by have := Digit.prime.pos; positivity)
    _ ≤ b₀^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by have := Digit.prime.pos; positivity) h)

lemma place_eq_high {a} (h : n = a + m) (x : DigitRing m) :
    place a n x = high (by omega) x := by
  rw [high_apply, place, show n-m = a by omega]

lemma place_place {a p} (h : a + n ≤ m) (x : DigitRing n) (b : ℕ) :
    place b p (place a m x) = place (b+a) p x := by
  rw [place, place_val h, ← mul_assoc, ← pow_add, place]

lemma cut_place {a} (h : a + m ≤ n) (x : DigitRing m) :
    cut a m (place a n x) = x := by
  rw [cut, place_val h, Nat.mul_div_cancel_left _ (by have := Digit.prime.pos; positivity), ZMod.natCast_zmod_val]

section chart

variable (a b : ℕ) (h : n = a + b)

private lemma joint_val (h : n = a + b) (x : DigitRing a) (y : DigitRing b) :
    (↑(x.val + b₀^a*y.val) : DigitRing n).val = x.val + b₀^a*y.val :=
  ZMod.val_natCast_of_lt (calc
    _ < b₀^a + b₀^a*y.val := Nat.add_lt_add_right (ZMod.val_lt x) _
    _ = b₀^a*y.val.succ := by rw [Nat.mul_succ, add_comm]
    _ ≤ b₀^a*b₀^b := Nat.mul_le_mul_left _ (ZMod.val_lt y)
    _ = b₀^n := by rw [← pow_add,h])

/-- Low digits first. -/
def chart : DigitRing n ≃ DigitRing a × DigitRing b where
  toFun x := (low (by omega) x, cut a b x)
  invFun p := ↑(p.1.val + b₀^a*p.2.val)
  left_inv x := by
    simp only
    rw [low_val, cut_top_val h.le, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    simp only
    apply Prod.ext <;> apply ZMod.val_injective
    · simp only
      rw [low_val, joint_val _ _ h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    · simp only
      rw [cut_top_val h.le, joint_val _ _ h, Nat.add_mul_div_left _ _ (by have := Digit.prime.pos; positivity),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]

lemma chart_apply (x : DigitRing n) :
    chart a b h x = (low (by omega) x, cut a b x) := rfl

lemma chart_symm_val (p : DigitRing a × DigitRing b) :
    ((chart a b h).symm p).val = p.1.val + b₀^a*p.2.val :=
  joint_val _ _ h ..

lemma chart_symm_frac (p : DigitRing a × DigitRing b) :
    ((chart a b h).symm p).frac = p.1.frac / b₀^b + p.2.frac := by
  subst n
  simp only [frac, chart_symm_val]
  push_cast
  rw [pow_add]
  have := Digit.prime.pos
  field_simp

lemma chart_symm_apply (p : DigitRing a × DigitRing b) :
    (chart a b h).symm p = place 0 n p.1 + high (by omega) p.2 := by
  change (↑(p.1.val + b₀^a*p.2.val) : DigitRing n) = _
  rw [Nat.cast_add, high_apply, show n-b = a by omega, place, pow_zero, one_mul]

theorem goodChart : GoodChart (chart a b h) where
  zero := by simp [chart_apply]
  add _ _ := map_add _ _ _
  translate x k := by
    obtain ⟨⟨q,s⟩,rfl⟩ := (chart a b h).symm.surjective x
    have : (chart a b h).symm (q,s) + (chart a b h).symm (0,k) =
        (chart a b h).symm (q,s+k) := by simp [chart_symm_apply, add_assoc]
    rw [this, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma good_proj : (goodChart a b h).proj =
    (low (by omega)).toAddMonoidHom := rfl

lemma good_incl : (goodChart a b h).incl = high (by omega) :=
  DFunLike.ext _ _ fun k => by rw [GoodChart.incl_apply]; simp [chart_symm_apply]

end chart

end DigitRing

end digits

/-! ### Words and labels at absolute positions -/

variable [Digit]

/-- Weight of a digit. -/
def tick (j : ℤ) : ℝ := (↑b₀ : ℝ) ^ j

lemma tick_pos (j : ℤ) : 0 < tick j := by have := Digit.prime.pos; unfold tick; positivity
lemma tick_ne (j : ℤ) : tick j ≠ 0 := (tick_pos j).ne'

lemma tick_add (i j : ℤ) : tick (i+j) = tick i * tick j :=
  zpow_add₀ (by have := Digit.prime.pos; positivity) _ _

@[simp] lemma tick_zero : tick 0 = 1 := by simp [tick]
@[simp] lemma tick_one : tick 1 = b₀ := by simp [tick]
@[simp] lemma tick_nat (n : ℕ) : tick n = (↑b₀ : ℝ)^n := by simp [tick]
@[simp] lemma tick_neg (j : ℤ) : tick (-j) = (tick j)⁻¹ := by simp [tick]

lemma tick_strict : StrictMono tick := by
  exact zpow_right_strictMono₀ (by exact_mod_cast Digit.prime.one_lt)

lemma Region.tick_len (J : Region) : tick J.lo * b₀ ^ J.len = tick J.hi := by
  rw [← tick_nat, ← tick_add, J.len_int, add_sub_cancel]

abbrev Word (J : Region) := DigitRing J.len

namespace Word
variable {J : Region}

/-- Nonnegative representative in absolute units. -/
def xy (x : Word J) : ℝ := tick J.lo * x.val

lemma xy_injective : Function.Injective (xy (J := J)) := by
  intro x y e
  apply ZMod.val_injective
  have := mul_left_cancel₀ (tick_ne J.lo) e
  exact_mod_cast this

lemma xy_nonneg (x : Word J) : 0 ≤ x.xy :=
  mul_nonneg (tick_pos _).le (by have := Digit.prime.pos; positivity)

lemma xy_lt (x : Word J) : x.xy < tick J.hi := by
  rw [xy, ← J.tick_len]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast ZMod.val_lt x) (tick_pos _)

@[simp] lemma xy_zero : (0 : Word J).xy = 0 := by simp [xy]

lemma xy_eq (x : Word J) : x.xy = tick J.hi * x.frac := by
  rw [xy, ← J.tick_len, DigitRing.frac]
  have := Digit.prime.pos
  field_simp

lemma tiny (h : J.len = 0) : Subsingleton (Word J) := by
  unfold Word DigitRing
  rw [h, pow_zero]
  infer_instance

variable {K L : Region} (p : J.Parts K L)
include p

/-- Split a band label at a concatenation (low part first).
This is `DigitRing.chart`; `split_xy` also characterizes it. -/
def split : Word J ≃ Word K × Word L :=
  DigitRing.chart _ _ p.1

lemma good_split : GoodChart (split p) := DigitRing.goodChart _ _ _

lemma join_xy (x : Word K × Word L) :
    ((split p).symm x).xy = x.1.xy + x.2.xy := by
  unfold xy
  rw [split, DigitRing.chart_symm_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    mul_add, ← mul_assoc _ _ (x.2.val : ℝ), ← tick_nat, ← tick_add]
  apply congrArg₂
  · rcases Nat.eq_zero_or_pos K.len with k|k
    · let := tiny k
      rw [Subsingleton.elim x.1 0]
      simp
    · rw [p.2.1 k]
  · rcases Nat.eq_zero_or_pos L.len with l|l
    · let := tiny l
      rw [Subsingleton.elim x.2 0]
      simp
    · rw [p.right_lo l]

lemma split_xy (x : Word J) :
    (split p x).1.xy + (split p x).2.xy = x.xy := by
  simpa using (join_xy p (split p x)).symm

end Word

/-- A vector of words (one per wire). -/
abbrev Labels {ι : Type} (B : DigitBand ι) := (i : ι) → Word (B i)

variable {ι κ : Type} {B L H : DigitBand ι}

/-- Split the label on every wire, low parts first. Good chart for the
low quotient, with ordinary digit section. -/
def DigitBand.Parts.split (p : B.Parts L H) : Labels B ≃ Labels L × Labels H :=
  OAI.NumberTheory.Transcendence.Schanuel.piChart (fun i => Word.split (p i))

theorem DigitBand.Parts.good (p : B.Parts L H) : GoodChart p.split :=
  OAI.NumberTheory.Transcendence.Schanuel.good_piChart _ fun i => Word.good_split (p i)

def Labels.xy (x : Labels B) : ι → ℝ := fun i => (x i).xy

lemma Labels.xy_injective : Function.Injective (xy (B := B)) :=
  fun _ _ h => funext fun i => Word.xy_injective (congrFun h i)

@[simp] lemma Labels.xy_apply (x : Labels B) (i : ι) : x.xy i = (x i).xy := rfl

@[simp] lemma DigitBand.Parts.join_xy (p : B.Parts L H) (x : Labels L × Labels H) :
    (p.split.symm x).xy = x.1.xy + x.2.xy := funext fun i => Word.join_xy (p i) _

lemma DigitBand.Parts.split_xy (p : B.Parts L H) (x : Labels B) :
    (p.split x).1.xy + (p.split x).2.xy = x.xy := by
  simpa using (p.join_xy (p.split x)).symm

abbrev DigitBand.pull (e : ι → κ) (C : DigitBand κ) : DigitBand ι :=
  fun i => C (e i)

/-- Split a parallel ribbon over a sum of wire-index sets. -/
def DigitBand.divide (C : DigitBand (ι ⊕ κ)) : Labels C ≃+
    Labels (C.pull Sum.inl) × Labels (C.pull Sum.inr) where
  toEquiv := Equiv.sumPiEquivProdPi _
  map_add' _ _ := rfl

/-- Transport along wire permutation (ribbon specified at the output). -/
def DigitBand.relabel (e : ι ≃ κ) (C : DigitBand κ) : Labels (C.pull e) ≃+ Labels C :=
  AddEquiv.symm {
    toEquiv := (Equiv.piCongrLeft _ e).symm
    map_add' _ _ := rfl
  }

@[simp] lemma DigitBand.relabel_symm (e : ι ≃ κ) (C : DigitBand κ) (x : Labels C) (i : ι) :
    (C.relabel e).symm x i = x (e i) := rfl

@[simp] lemma DigitBand.relabel_apply (e : ι ≃ κ) (C : DigitBand κ) (x : Labels (C.pull e)) (i : ι) :
    C.relabel e x (e i) = x i :=
  congrFun ((C.relabel e).symm_apply_apply x) i

/-- Transport by shifting the band on each wire. -/
def DigitBand.slide (c : ι → ℤ) (B : DigitBand ι) :
    Labels B ≃+ Labels (B.shift c) :=
  AddEquiv.piCongrRight fun _ => (ZMod.ringEquivCongr (by simp)).toAddEquiv

@[simp] lemma DigitBand.slide_val (c : ι → ℤ) (x : Labels B) (i : ι) :
    (B.slide c x i).val = (x i).val :=
  ZMod.ringEquivCongr_val _ _

@[simp] lemma DigitBand.slide_xy (c : ι → ℤ) (x : Labels B) (i : ι) :
    (B.slide c x i).xy = tick (c i) * (x i).xy := by
  rw [Word.xy, slide_val, Word.xy]
  simp only [shift_apply, Region.shift_lo, tick_add]
  ring

lemma width_labels [Fintype ι] (B : DigitBand ι) :
    width (Labels B) = (∑ i, ((B i).len : ℝ)) * Real.log b₀ := by
  simp only [width, Labels, Word, DigitRing, Nat.card_pi, Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum]
  push_cast
  rw [Real.log_pow]
  push_cast
  rfl

lemma width_all [Finite ι] (J : Region) :
    width (Labels (J.all ι)) = Nat.card ι * J.len * Real.log b₀ := by
  cases nonempty_fintype ι
  simp [width_labels, Nat.card_eq_fintype_card]

lemma width_radial [Finite ι] (n : ℕ) :
    width (Labels (radial n : DigitBand ι)) = Nat.card ι * (2*(n:ℝ)) * Real.log b₀ := by
  simp [radial, width_all]

end OAI.NumberTheory.Transcendence.PeriodBounds
