module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Chart

/-!
# Cyclic groups for dyadic digital registers

Bits n is `ZMod (2^n)`. Bits.chart is the low-quotient/high-subgroup chart;
we use unsigned representatives. Line n uses two copies (complex); ComplexDigits n ι is indexed by ι.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

abbrev Bits (n : ℕ) := ZMod (2^n)
abbrev Line (n : ℕ) := Bits n × Bits n
abbrev Chip (n : ℕ) (ι : Type) := ι → Bits n
abbrev ComplexDigits (n : ℕ) (ι : Type) := ι → Line n

namespace Bits

variable {n m : ℕ}

def frac (x : Bits n) : ℝ := x.val / (2:ℝ)^n

lemma frac_nonneg (x : Bits n) : 0 ≤ x.frac := by unfold frac; positivity

lemma frac_lt_one (x : Bits n) : x.frac < 1 :=
  (div_lt_one (by positivity)).2 (by exact_mod_cast ZMod.val_lt x)

lemma frac_mem (x : Bits n) : x.frac ∈ Set.Ico (0:ℝ) 1 :=
  ⟨frac_nonneg x, frac_lt_one x⟩

@[simp] lemma frac_zero : (0 : Bits n).frac = 0 := by simp [frac]

/-- The carry is 0 or 1. -/
lemma val_carry (x y : Bits n) :
    (x + y).val = x.val + y.val ∨ (x + y).val + 2^n = x.val + y.val := by
  rcases lt_or_ge (x.val + y.val) (2^n) with h | h
  · exact .inl (ZMod.val_add_of_lt h)
  · right; rw [ZMod.val_add_of_le h, Nat.sub_add_cancel h]

lemma frac_add (x y : Bits n) :
    (x + y).frac = x.frac + y.frac ∨ (x + y).frac + 1 = x.frac + y.frac := by
  simp only [frac, ← add_div]
  rcases val_carry x y with h | h
  · exact .inl (by rw [h, Nat.cast_add])
  right
  rw [div_add_one (by positivity)]
  congr 1
  exact_mod_cast h

lemma width_eq : width (Bits n) = n * Real.log 2 := by
  simp [width, Bits, Real.log_pow]

/-- Quotient by the high digits. -/
def low (h : m ≤ n) : Bits n →+* Bits m :=
  ZMod.castHom (pow_dvd_pow _ h) _

lemma low_apply (h : m ≤ n) (x : Bits n) : low h x = (x.val : Bits m) :=
  ZMod.cast_eq_val x

lemma low_val (h : m ≤ n) (x : Bits n) : (low h x).val = x.val % 2^m := by
  rw [low_apply, ZMod.val_natCast]

@[simp] lemma low_self (x : Bits n) : low (le_refl n) x = x := by simp [low_apply]

@[simp] lemma low_comp {p} (h₁ : m ≤ n) (h₂ : p ≤ m) (x : Bits n) :
    low h₂ (low h₁ x) = low (h₂.trans h₁) x := by
  rw [low_apply h₁, map_natCast, low_apply]

/-- Embed as high digits. -/
def high (h : m ≤ n) : Bits m →+ Bits n where
  toFun x := ↑(2^(n-m)*x.val)
  map_zero' := by simp
  map_add' x y := by
    rcases val_carry x y with h' | h'
    · rw [h', mul_add, Nat.cast_add]
    rw [← Nat.cast_add, ← mul_add, ← h', mul_add, ← pow_add,
      Nat.sub_add_cancel h, Nat.cast_add, ZMod.natCast_self (2 ^ n), add_zero]

lemma high_apply (h : m ≤ n) (x : Bits m) :
    high h x = ↑(2^(n-m)*x.val) := rfl

lemma high_val (h : m ≤ n) (x : Bits m) :
    (high h x).val = 2^(n-m)*x.val :=
  ZMod.val_natCast_of_lt (calc
    _ < 2^(n-m)*2^m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by positivity)
    _ = 2^n := by rw [← pow_add, Nat.sub_add_cancel h])

@[simp] lemma high_self (x : Bits n) : high (le_refl n) x = x := by simp [high_apply]

@[simp] lemma high_comp {p} (h₁ : m ≤ n) (h₂ : p ≤ m) (x : Bits p) :
    high h₁ (high h₂ x) = high (h₂.trans h₁) x := by
  rw [high_apply h₁, high_val, ← mul_assoc, ← pow_add,
    show n-m + (m-p) = n-p by omega, high_apply]

lemma frac_high (h : m ≤ n) (x : Bits m) : (high h x).frac = x.frac := by
  unfold frac
  rw [high_val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ (2:ℝ) (by norm_num) h]
  field_simp

lemma high_intCast (h : m ≤ n) (z : ℤ) :
    high h z = 2^(n-m) * z := by
  suffices high h 1 = 2^(n-m) by
    rw [← zsmul_one, map_zsmul, this, zsmul_eq_mul, mul_comm]
  rcases m with _ | m
  · rw [Nat.sub_zero, high_apply]
    have : (2: Bits n)^n = 0 := by exact_mod_cast ZMod.natCast_self (2^n)
    simp [this]
  · rw [high_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]
    simp

/-- Extract m bits starting at exponent a (truncate above if necessary). Does not
in general preserve addition, due to carry. -/
def cut (a m : ℕ) (x : Bits n) : Bits m := ↑(x.val / 2^a)

/-- Insert bits starting at exponent a. -/
def place (a n : ℕ) (x : Bits m) : Bits n := ↑(2^a*x.val)

lemma cut_val (a m : ℕ) (x : Bits n) :
    (cut a m x).val = x.val / 2^a % 2^m :=
  ZMod.val_natCast ..

lemma cut_top_val {a} (h : n ≤ a+m) (x : Bits n) :
    (cut a m x).val = x.val / 2^a :=
  ZMod.val_natCast_of_lt (by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact (ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

lemma cut_zero_eq_low (h : m ≤ n) (x : Bits n) :
    cut 0 m x = low h x := by simp [cut, low_apply]

@[simp] lemma cut_zero (a : ℕ) : cut a m (0 : Bits n) = 0 := by simp [cut]
@[simp] lemma cut_self (x : Bits n) : cut 0 n x = x := by simp [cut]
@[simp] lemma place_zero (a : ℕ) : place a m (0 : Bits n) = 0 := by simp [place]
@[simp] lemma place_self (x : Bits n) : place 0 n x = x := by simp [place]

lemma cut_cut (a b : ℕ) (x : Bits n) {p} (h : b + p ≤ m) :
    cut b p (cut a m x) = cut (a+b) p x := by
  apply ZMod.val_injective
  rw [cut_val, cut_val, cut_val, pow_add, ← Nat.div_div_eq_div_mul,
    show 2^m = 2^b*2^(m-b) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]

lemma place_val {a : ℕ} (h : a + m ≤ n) (x : Bits m) :
    (place a n x).val = 2^a*x.val :=
  ZMod.val_natCast_of_lt (calc
    _ < 2^a*2^m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by positivity)
    _ ≤ 2^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h)

lemma place_eq_high {a} (h : n = a + m) (x : Bits m) :
    place a n x = high (by omega) x := by
  rw [high_apply, place, show n-m = a by omega]

lemma place_place {a p} (h : a + n ≤ m) (x : Bits n) (b : ℕ) :
    place b p (place a m x) = place (b+a) p x := by
  rw [place, place_val h, ← mul_assoc, ← pow_add, place]

lemma cut_place {a} (h : a + m ≤ n) (x : Bits m) :
    cut a m (place a n x) = x := by
  rw [cut, place_val h, Nat.mul_div_cancel_left _ (by positivity), ZMod.natCast_zmod_val]

section chart

variable (a b : ℕ) (h : n = a + b)

private lemma joint_val (h : n = a + b) (x : Bits a) (y : Bits b) :
    (↑(x.val + 2^a*y.val) : Bits n).val = x.val + 2^a*y.val :=
  ZMod.val_natCast_of_lt (calc
    _ < 2^a + 2^a*y.val := Nat.add_lt_add_right (ZMod.val_lt x) _
    _ = 2^a*y.val.succ := by rw [Nat.mul_succ, add_comm]
    _ ≤ 2^a*2^b := Nat.mul_le_mul_left _ (ZMod.val_lt y)
    _ = 2^n := by rw [← pow_add,h])

/-- Low bits first. -/
def chart : Bits n ≃ Bits a × Bits b where
  toFun x := (low (by omega) x, cut a b x)
  invFun p := ↑(p.1.val + 2^a*p.2.val)
  left_inv x := by
    simp only
    rw [low_val, cut_top_val h.le, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    simp only
    apply Prod.ext <;> apply ZMod.val_injective
    · simp only
      rw [low_val, joint_val _ _ h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    · simp only
      rw [cut_top_val h.le, joint_val _ _ h, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]

lemma chart_apply (x : Bits n) :
    chart a b h x = (low (by omega) x, cut a b x) := rfl

lemma chart_symm_val (p : Bits a × Bits b) :
    ((chart a b h).symm p).val = p.1.val + 2^a*p.2.val :=
  joint_val _ _ h ..

lemma chart_symm_frac (p : Bits a × Bits b) :
    ((chart a b h).symm p).frac = p.1.frac / 2^b + p.2.frac := by
  subst n
  simp only [frac, chart_symm_val]
  push_cast
  rw [pow_add]
  field_simp

lemma chart_symm_apply (p : Bits a × Bits b) :
    (chart a b h).symm p = place 0 n p.1 + high (by omega) p.2 := by
  change (↑(p.1.val + 2^a*p.2.val) : Bits n) = _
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

end Bits

/-! ### Parallel application -/

def piChart {ι : Type} {X Q K : ι → Type} (e : ∀ i, X i ≃ Q i × K i) :
    (∀ i, X i) ≃ (∀ i, Q i) × (∀ i, K i) :=
  (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow ι Q K)

section
variable {ι : Type} {X Q K : ι → Type} (e : ∀ i, X i ≃ Q i × K i)

lemma piChart_apply (x) :
    piChart e x = (fun i ↦ (e i (x i)).1, fun i ↦ (e i (x i)).2) := rfl

lemma piChart_symm_apply (p) :
    (piChart e).symm p = fun i ↦ (e i).symm (p.1 i, p.2 i) := rfl

lemma good_piChart [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)]
    [∀ i, AddCommGroup (K i)] (g : ∀ i, GoodChart (e i)) :
    GoodChart (piChart e) where
  zero := Prod.ext
      (funext fun i ↦ congrArg Prod.fst (g i).zero)
      (funext fun i ↦ congrArg Prod.snd (g i).zero)
  add x y := funext fun i ↦ (g i).add (x i) (y i)
  translate x k := funext fun i ↦ (g i).translate (x i) (k i)

end

namespace Line

variable {n : ℕ} (a b : ℕ) (h : n = a + b)

def chart : Line n ≃ Line a × Line b :=
  zipChart (Bits.chart a b h) (Bits.chart a b h)

theorem goodChart : GoodChart (chart a b h) :=
  (Bits.goodChart ..).zip (Bits.goodChart ..)

def cut (a m : ℕ) (x : Line n) : Line m := (x.1.cut a m, x.2.cut a m)

/-- Real display coordinates. -/
def frac (x : Line n) : ℂ := ⟨x.1.frac, x.2.frac⟩

lemma width_eq : width (Line n) = 2*n*Real.log 2 := by
  rw [Line, width_prod, Bits.width_eq]
  ring

end Line

private lemma width_arrow (X ι : Type) [Alphabet X] [Finite ι] :
    width (ι → X) = Nat.card ι * width X := by
  simp [width, Nat.card_fun, Real.log_pow]

namespace Chip

variable {n : ℕ} (a b : ℕ) (h : n = a + b) (ι : Type)

def chart : Chip n ι ≃ Chip a ι × Chip b ι := piChart fun _ ↦ Bits.chart a b h

theorem goodChart : GoodChart (chart a b h ι) := good_piChart _ fun _ ↦ Bits.goodChart ..

lemma width_eq [Finite ι] : width (Chip n ι) = Nat.card ι * (n*Real.log 2) := by
  rw [Chip, width_arrow, Bits.width_eq]

end Chip

namespace ComplexDigits

variable {n : ℕ} (a b : ℕ) (h : n = a + b) (ι : Type)

def chart : ComplexDigits n ι ≃ ComplexDigits a ι × ComplexDigits b ι := piChart fun _ ↦ Line.chart a b h

theorem goodChart : GoodChart (chart a b h ι) := good_piChart _ fun _ ↦ Line.goodChart ..

lemma width_eq [Finite ι] : width (ComplexDigits n ι) = Nat.card ι * (2*n*Real.log 2) := by
  rw [ComplexDigits, width_arrow, Line.width_eq]

variable {ι}

def cut (a m : ℕ) (x : ComplexDigits n ι) : ComplexDigits m ι := fun i ↦ (x i).cut a m

/-- Two real coordinates in each slot. -/
def bits (n : ℕ) (ι : Type) : ComplexDigits n ι ≃+ Chip n (ι ⊕ ι) where
  toFun x := Sum.elim (fun i ↦ (x i).1) (fun i ↦ (x i).2)
  invFun x i := (x (.inl i), x (.inr i))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl

lemma bits_apply (x : ComplexDigits n ι) :
    bits n ι x = Sum.elim (fun i ↦ (x i).1) (fun i ↦ (x i).2) := rfl

lemma bits_symm_apply (x : Chip n (ι ⊕ ι)) (i : ι) :
    (bits n ι).symm x i = (x (.inl i), x (.inr i)) := rfl

end ComplexDigits

end OAI.NumberTheory.Transcendence.Schanuel
