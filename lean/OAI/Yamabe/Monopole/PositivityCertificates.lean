module

public import OAI.Yamabe.MomentMap.Representation
public import OAI.Yamabe.Monopole.HessianCertificates
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! The interval calculations imply the corresponding real and complex quadratic form inequalities. -/

namespace OAI

/-! Soundness of the PSD checker. -/

noncomputable section
namespace Yamabe.Monopole.Calibration.Hessian

theorem dpN : 0 < denominator := by decide
theorem dp : (0 : ℝ) < denominator := Nat.cast_pos.mpr dpN

/-- Agreement up to rounding error. -/
def Covers (a : DyadicInterval) (x : ℝ) : Prop :=
    |denominator*x - (a.positivePart - (a.negativePart : ℝ))| ≤ a.radius

namespace Covers

variable {x y : ℝ} {a b : DyadicInterval}

theorem inhabited_ball (a : DyadicInterval) : ∃ x, Covers a x := by
  refine ⟨(a.positivePart - (a.negativePart : ℝ)) / denominator, ?_⟩
  simp [Covers, mul_div_cancel₀ _ dp.ne']

theorem neg (h : Covers a x) : Covers a.neg (-x) := by
  change |_ - ((a.negativePart : ℝ) - a.positivePart)| ≤ a.radius
  rwa [mul_neg, ← neg_sub (a.positivePart : ℝ), ← neg_sub', abs_neg]

theorem add (h : Covers a x) (k : Covers b y) : Covers (a.add b) (x+y) := by
  simp only [Covers, DyadicInterval.add, Nat.add_eq, Nat.cast_add, mul_add]
  rw [add_sub_add_comm, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem mag (a : DyadicInterval) : |(a.positivePart : ℝ)-a.negativePart| ≤ a.positivePart +
    (a.negativePart : ℝ) := by
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.positivePart, Nat.cast_nonneg (α := ℝ) a.negativePart]

theorem mag' (h : Covers a x) :
    |denominator*x| ≤ a.positivePart + (a.negativePart : ℝ) + a.radius := by
  unfold Covers at h
  rw [← sub_add_cancel (denominator*x) (a.positivePart - (a.negativePart : ℝ)), add_comm]
  exact (abs_add_le _ _).trans (add_le_add (mag a) h)

theorem div_bound (k : Nat) :
    denominator * ((k / denominator : Nat) : ℝ) ≤ k ∧ (k : ℝ) ≤ denominator * (((k / denominator : Nat) : ℝ) + 1) := by
  constructor
  · exact_mod_cast Nat.mul_div_le k denominator
  · exact_mod_cast (Nat.lt_mul_div_succ k dpN).le

theorem toround (p n r : Nat) (x : ℝ) (h : |denominator*(denominator*x) - (p - (n : ℝ))| ≤ r) :
    Covers ⟨p/denominator, n/denominator, r/denominator + 2⟩ x := by
  simp only [Covers, Nat.cast_add, Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ dp
  rw [← abs_of_pos dp, ← abs_mul]
  simp only [abs_of_pos dp, abs_le] at *
  constructor <;> linarith [div_bound p, div_bound n, div_bound r]

theorem mul (h : Covers a x) (k : Covers b y) : Covers (a.mulRaw b) (x*y) := by
  unfold DyadicInterval.mulRaw
  apply toround
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
  rw [show denominator * (denominator * (x*y)) -
    ((a.positivePart*b.positivePart + a.negativePart*b.negativePart : ℝ) - (a.positivePart*b.negativePart + a.negativePart*b.positivePart : ℝ)) =
    (a.positivePart - (a.negativePart : ℝ)) * (denominator*y - (b.positivePart - (b.negativePart : ℝ))) +
    (denominator*x - (a.positivePart - (a.negativePart : ℝ))) * (denominator*y) from by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (mag a) k (abs_nonneg _) (by positivity))
    (mul_le_mul h k.mag' (abs_nonneg _) (by positivity))

theorem bound (h : Covers a x) : |denominator*x| ≤ (a.bound : ℝ) := by
  suffices |(a.positivePart : ℝ) - a.negativePart| ≤ ((a.positivePart - a.negativePart + (a.negativePart - a.positivePart) : Nat) : ℝ) by
    rw [← sub_add_cancel (denominator*x) (a.positivePart - (a.negativePart : ℝ)), add_comm]
    unfold DyadicInterval.bound
    rw [Nat.add_eq, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add this h)
  rcases le_total a.positivePart a.negativePart with hi | hi
  · rw [Nat.sub_eq_zero_of_le hi, zero_add, Nat.cast_sub hi, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hi)
  · rw [Nat.sub_eq_zero_of_le hi, add_zero, Nat.cast_sub hi, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hi)

end Covers

def EnclosesReal : RealCoefficient → ℝ → Prop
  | none => fun x => x = 0
  | some a => Covers a

namespace EnclosesReal

variable {x y : ℝ} {a b : RealCoefficient}

theorem cnat (k : Nat) : EnclosesReal (cnat k) k := by
  simp [EnclosesReal, Hessian.cnat, Covers, mul_comm]

theorem neg (h : EnclosesReal a x) : EnclosesReal (cneg a) (-x) := by
  cases a
  · exact neg_eq_zero.mpr h
  · exact Covers.neg h

theorem add (h : EnclosesReal a x) (k : EnclosesReal b y) : EnclosesReal (cadd a b) (x+y) := by
  cases a
  · rw [show x = 0 from h, zero_add]; exact k
  · cases b
    · rw [show y = 0 from k, add_zero]; exact h
    · exact Covers.add h k

theorem mul (h : EnclosesReal a x) (k : EnclosesReal b y) : EnclosesReal (cmul a b) (x*y) := by
  cases a
  · rw [show x = 0 from h, zero_mul]; rfl
  · cases b
    · rw [show y = 0 from k, mul_zero]; rfl
    · exact Covers.mul h k

end EnclosesReal

/-- Interval polynomial is compatible with this value, when tags are evaluated as `v`. -/
inductive Eval (v : Nat → Nat → ℝ) : Form → ℝ → Prop where
  | nil : Eval v .nil 0
  | cons {i j : Nat} {a : DyadicInterval} {t : Form} {c x : ℝ} (hc : Covers a c) (h : Eval v t x) :
      Eval v (.cons i j a t) (c * v i j + x)

abbrev Lin (u : Nat → ℝ) := Eval (fun i _ => u i)
abbrev Quad (u : Nat → ℝ) := Eval (fun i j => u i * u j)

namespace Eval

variable {v : Nat → Nat → ℝ} {p q : Form} {x y : ℝ}

theorem nonempty (v : Nat → Nat → ℝ) (p : Form) : ∃ x, Eval v p x := by
  induction p with
  | nil => exact ⟨_, .nil⟩
  | cons _ _ a _ ih =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, hc⟩ := Covers.inhabited_ball a
    exact ⟨_, .cons hc h⟩

theorem neg (h : Eval v p x) : Eval v p.neg (-x) := by
  induction h with
  | nil => rw [neg_zero]; exact .nil
  | cons hc _ ih =>
    rw [neg_add, ← neg_mul]
    exact .cons hc.neg ih

theorem add_unfold (i j k l : Nat) (a b : DyadicInterval) (t s : Form) :
    (Form.cons i j a t).add (.cons k l b s) =
    Bool.rec (.cons k l b ((Form.cons i j a t).add s))
      (Bool.rec (.cons i j a (t.add (.cons k l b s)))
        (.cons i j (a.add b) (t.add s)) (Nat.beq i k && Nat.beq j l))
      (Nat.ble (Form.key i j) (Form.key k l)) := rfl

theorem add (h : Eval v p x) (k : Eval v q y) : Eval v (p.add q) (x+y) := by
  induction h generalizing q y with
  | nil => rw [zero_add]; exact k
  | @cons i j a t c x hc _ ih =>
    induction k with
    | nil =>
      rw [add_zero]; exact .cons hc ‹_›
    | @cons k l b s d y hd h' ih' =>
      rw [add_unfold]
      cases Nat.ble (Form.key i j) (Form.key k l)
      · rw [add_left_comm]
        exact .cons hd ih'
      · cases htest : (Nat.beq i k && Nat.beq j l)
        · rw [add_assoc]
          exact .cons hc (ih (.cons hd h'))
        · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp htest
          have h₃ := Nat.eq_of_beq_eq_true h₁
          have h₄ := Nat.eq_of_beq_eq_true h₂
          subst k; subst l
          rw [add_add_add_comm, ← add_mul]
          exact .cons (hc.add hd) (ih h')

theorem smul {a : RealCoefficient} {c : ℝ} (h : Eval v p x) (hc : EnclosesReal a c) :
    Eval v (p.smul a) (c * x) := by
  cases a
  · rw [show c = 0 from hc, zero_mul]; exact .nil
  · induction h with
    | nil => rw [mul_zero]; exact .nil
    | cons hd _ ih =>
      rw [mul_add, ← mul_assoc]
      exact .cons (Covers.mul hc hd) ih

theorem linear (u : Nat → ℝ) (i : Nat) : Lin u (Form.linear i) (u i) := by
  suffices Lin u (Form.linear i) (1 * u i + 0) by simpa using this
  exact .cons (by simp [Covers]) .nil

variable {u : Nat → ℝ}

theorem symm {i j : Nat} {a : DyadicInterval} {c : ℝ} (hc : Covers a c) (h : Quad u p x) :
    Quad u (Form.consSym i j a p) (c * (u i * u j) + x) := by
  unfold Form.consSym
  cases Nat.ble i j
  · rw [mul_comm (u i)]; exact .cons hc h
  · exact .cons hc h

theorem prodHead {i : Nat} {a : DyadicInterval} {c : ℝ} (hc : Covers a c) (h : Lin u p x) :
    Quad u (p.prodHead i a) (c * u i * x) := by
  induction h with
  | nil => rw [mul_zero]; exact .nil
  | @cons k _ b t d y hd _ ih =>
    rw [mul_add, mul_mul_mul_comm]
    exact symm (hc.mul hd) ih

theorem sq (h : Lin u p x) : Quad u p.sq (x^2) := by
  induction h with
  | nil => rw [zero_pow (by decide : 2 ≠ 0)]; exact .nil
  | @cons i _ a t c x hc h ih =>
    rw [show (c * u i + x)^2 = (c*c) * (u i * u i) + ((c+c) * u i * x + x^2) by ring]
    exact .cons (hc.mul hc) (Eval.add (prodHead (hc.add hc) h) ih)

theorem bound {M : ℝ} (h : Eval v p x) (hv : ∀ i j, |v i j| ≤ M) :
    |denominator*x| ≤ p.bound * M := by
  induction h with
  | nil =>
    change _ ≤ ((0 : Nat) : ℝ) * M
    simp
  | @cons i j a t c x hc _ ih =>
    change _ ≤ ((a.bound + t.bound : Nat) : ℝ) * M
    rw [mul_add, ← mul_assoc, Nat.cast_add, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul hc.bound (hv i j) (abs_nonneg _) (by positivity)) ih

theorem residual_le (h : Quad u p x) (s : List Form) :
    ∃ y ≤ x, Quad u (residual p s) y := by
  induction s with
  | nil => exact ⟨_, le_rfl, h⟩
  | cons q s ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨r, hr⟩ : ∃ r, Lin u q r := nonempty _ _
    exact ⟨-(r^2)+y, by linarith [sq_nonneg r], Eval.add (Eval.sq hr).neg he⟩

theorem lower {M : ℝ} (h : Quad u p x) (hc : ∃ s, check p s = true)
    (hv : ∀ i, (u i)^2 ≤ M) : -(M/16) ≤ x := by
  obtain ⟨s, hcheck⟩ := hc
  have hcheck' : (16 : ℝ) * (residual p s).bound ≤ denominator := by
    exact_mod_cast (show 16 * (residual p s).bound ≤ denominator from Nat.le_of_ble_eq_true hcheck)
  obtain ⟨y, hy, he⟩ := residual_le h s
  apply le_trans _ hy
  have hM := (sq_nonneg _).trans (hv 0)
  have hb : |denominator*y| ≤ (residual p s).bound * M := Eval.bound he fun i j => by
    rw [abs_le]
    constructor <;> linarith only [hv i, hv j, sq_nonneg (u i + u j), sq_nonneg (u i - u j)]
  apply le_of_mul_le_mul_left _ dp
  linarith only [(abs_le.mp hb).1, mul_le_mul_of_nonneg_right hcheck' hM]

end Eval

/-! Intervals enclose the coefficients of the gauge actions at the centers. -/

open Yamabe.MomentMap

def Pure (a : RealCoefficient) (x : ℂ) := EnclosesReal a x.re ∧ x.im = 0

namespace Pure

variable {a b : RealCoefficient} {x y : ℂ}

theorem real {x : ℝ} (h : EnclosesReal a x) : Pure a x := ⟨h, rfl⟩

theorem neg (h : Pure a x) : Pure (cneg a) (-x) :=
  ⟨h.1.neg, neg_eq_zero.mpr h.2⟩

theorem mul (h : Pure a x) (k : Pure b y) : Pure (cmul a b) (x*y) := by
  simpa [Pure, h.2, k.2] using h.1.mul k.1

theorem nat (n : Nat) : Pure (cnat n) n := by simpa using real (EnclosesReal.cnat n)

theorem zero : Pure none 0 := ⟨rfl, rfl⟩
theorem one : Pure (cnat 1) 1 := by simpa using nat 1

theorem sqrt_two_bounds :
    1414213562373095048801/10^21 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ 1414213562373095048802/10^21 := by
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

theorem encl_sqrt {x : ℝ} (hx : 0 ≤ x) (n : Nat)
    (h1 : (((n:ℝ) - 1)/denominator)^2 ≤ x)
    (h2 : x ≤ (((n:ℝ) + 1)/denominator)^2) :
    Pure (cen n) (Real.sqrt x) := by
  have hd : (0:ℝ) < denominator := by norm_num [denominator]
  have l : ((n:ℝ)-1)/denominator ≤ Real.sqrt x :=
    (le_abs_self _).trans (by rwa [← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff hx])
  have u : Real.sqrt x ≤ ((n:ℝ)+1)/denominator :=
    Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  rw [div_le_iff₀ hd] at l
  rw [le_div_iff₀ hd] at u
  apply real
  simp [cen, EnclosesReal, Covers, abs_le]
  constructor <;> linarith

theorem root : Pure rt (Real.sqrt 2) := by
  exact encl_sqrt (by positivity) _ (by norm_num [denominator]) (by norm_num [denominator])

theorem kk : Pure kap kappa := by
  suffices EnclosesReal kap (Real.sqrt 2 / 4) by simpa [kappa] using real this
  simp [kap, cen, EnclosesReal, Covers, denominator, abs_le]
  constructor <;> linarith only [sqrt_two_bounds]

theorem ff : Pure f (Real.sqrt (1-Real.sqrt 2/2)) := by
  apply encl_sqrt
  all_goals try norm_num [denominator]
  all_goals linarith only [sqrt_two_bounds]

theorem aa : Pure a0 (Real.sqrt ((Real.sqrt 2-1)/2)) := by
  apply encl_sqrt
  all_goals try norm_num [denominator]
  all_goals linarith only [sqrt_two_bounds]

theorem hh : Pure half (1/2) := by
  norm_num [Pure, half, EnclosesReal, Covers, denominator]

theorem sign_certified (i : Fin 2) : Pure (sgn i) (sign i) := by
  unfold sgn sign
  split
  · exact one
  · exact one.neg

end Pure

@[expose] public def singular (c : Fin 2) : CoefficientSpace
  | .inl (a, b, e) =>
      if a = 0 ∧ b = 0 ∧ e = 1 then Real.sqrt (1-Real.sqrt 2/2)
      else if a = 1 ∧ b = 0 ∧ e = 0 then Real.sqrt (1-Real.sqrt 2/2)
      else 0
  | .inr (a, s, d) =>
      if d = c then (if a = 0 ∧ s = 0 then Real.sqrt ((Real.sqrt 2-1)/2) else 0)
      else (if a = 1 ∧ s = 1 then Real.sqrt ((Real.sqrt 2-1)/2) else 0)

@[expose] public def Center.v : Center → CoefficientSpace
  | .reg => referenceVector
  | .plus => singular 0
  | .minus => singular 1

theorem reg_certified (w : W) : Pure (reg w) (referenceVector w) := by
  rcases w with ⟨a, b, c⟩ | ⟨a, s, d⟩ <;>
    simp only [reg, referenceVector, regular] <;>
    split_ifs <;>
    first | exact Pure.kk | exact Pure.kk.neg | exact Pure.hh | exact Pure.zero

theorem sing_certified (c : Fin 2) (w : W) : Pure (sing c w) (singular c w) := by
  rcases w with ⟨a, b, e⟩ | ⟨a, s, d⟩ <;>
    simp only [sing, singular] <;>
    split_ifs <;>
    first | exact Pure.ff | exact Pure.aa | exact Pure.zero

theorem center_certified (s : Center) (w : W) : Pure (center s w) (s.v w) := by
  cases s
  · exact reg_certified w
  · exact sing_certified 0 w
  · exact sing_certified 1 w

def EnclosesComplex (a : ComplexInterval) (x : ℂ) := EnclosesReal a.r x.re ∧ EnclosesReal a.i x.im

namespace EnclosesComplex
variable {a b : ComplexInterval} {r : RealCoefficient} {x y : ℂ}

theorem neg (h : EnclosesComplex a x) : EnclosesComplex a.neg (-x) := ⟨h.1.neg, h.2.neg⟩
theorem add (h : EnclosesComplex a x) (k : EnclosesComplex b y) : EnclosesComplex (a.add b) (x+y) :=
  ⟨h.1.add k.1, h.2.add k.2⟩
theorem sub (h : EnclosesComplex a x) (k : EnclosesComplex b y) : EnclosesComplex (a.add b.neg)
    (x-y) :=
  h.add k.neg

theorem scalel (h : Pure r y) (k : EnclosesComplex a x) : EnclosesComplex (a.scale r) (y*x) := by
  rw [EnclosesComplex, Complex.mul_re, Complex.mul_im, h.2, zero_mul, zero_mul, sub_zero, add_zero]
  exact ⟨h.1.mul k.1, h.1.mul k.2⟩

theorem scaler (k : EnclosesComplex a x) (h : Pure r y) : EnclosesComplex (a.scale r) (x*y) := by
  rw [mul_comm]
  exact scalel h k

theorem zero : EnclosesComplex (rz none) 0 := ⟨rfl, rfl⟩
theorem one : EnclosesComplex (rz (cnat 1)) 1 := ⟨Pure.one.1, rfl⟩
theorem i_certified : EnclosesComplex iz Complex.I := ⟨rfl, Pure.one.1⟩

theorem gen_certified (i j : A) : EnclosesComplex (gen i j) (generator i j) := by
  rcases i with ⟨k, h⟩ | ⟨⟩ <;> rcases j with ⟨l, g⟩ | ⟨⟩
  · by_cases he : k = l
    · fin_cases h <;> fin_cases g <;>
        simp [gen, generator, direction, he, zero, one, i_certified, i_certified.neg]
    · fin_cases h <;> simp [gen, generator, direction, he, zero]
  · fin_cases h <;> simp [gen, generator, direction, zero]
  · simp [gen, generator, direction, zero]
  · simp [gen, generator, direction, one]

variable {T : A → ComplexInterval} {T' : LieCoordinates}

theorem dbl_certified {u : Fin 2 → RealCoefficient} {u' : Fin 2 → ℂ}
    (h : ∀ i, EnclosesComplex (T i) (T' i))
    (k : Fin 3) (hu : ∀ i, Pure (u i) (u' i)) (a : Fin 2) :
    EnclosesComplex (dbl T k u a) (doublet T' k u' a) := by
  fin_cases a
  · exact ((h _).scaler (hu _)).add ((h _).scaler (hu _))
  · exact ((h _).scaler (hu _)).sub ((h _).scaler (hu _))

theorem tri_certified {u : Fin 3 → RealCoefficient} {u' : Fin 3 → ℂ}
    (h : ∀ i, EnclosesComplex (T i) (T' i))
    (hu : ∀ i, Pure (u i) (u' i)) (s : Fin 3) :
    EnclosesComplex (tri T u s) (triplet T' u' s) := by
  have h2 : Pure (cnat 2) 2 := by simpa using Pure.nat 2
  fin_cases s
  · exact ((scalel h2 (h _)).scaler (hu _)).add ((scalel Pure.root (h _)).scaler (hu _))
  · exact scalel Pure.root (((h _).scaler (hu _)).add ((h _).scaler (hu _)))
  · exact ((scalel Pure.root (h _)).scaler (hu _)).sub ((scalel h2 (h _)).scaler (hu _))

theorem acted_certified {v : W → RealCoefficient} {v' : CoefficientSpace}
    (h : ∀ i, EnclosesComplex (T i) (T' i))
    (hv : ∀ i, Pure (v i) (v' i)) (w : W) :
    EnclosesComplex (acted T v w) (act T' v' w) := by
  rcases w with ⟨a, b, c⟩ | ⟨a, s, d⟩ <;> simp only [acted, act]
  · apply add
    · apply add <;> apply dbl_certified h <;> exact fun _ => hv _
    · apply dbl_certified h
      exact fun _ => hv _
  · apply add
    · apply add
      · apply dbl_certified h
        exact fun _ => hv _
      · apply tri_certified h
        exact fun _ => hv _
    · exact (scalel (Pure.sign_certified _) (h _)).scaler (hv _)

end EnclosesComplex

@[expose] public def response (s : Center) (i : A) : CoefficientSpace := act (generator i) s.v

theorem response_certified (s : Center) (i : A) (w : W) :
    EnclosesComplex (acted (gen i) (center s) w) (response s i w) :=
  EnclosesComplex.acted_certified (EnclosesComplex.gen_certified i) (center_certified s) w

open scoped ComplexConjugate

def jsign : W → ℂ
  | .inl (a, b, c) => -sign a * sign b * sign c
  | .inr (a, s, _) => -sign a * (if s = 1 then -1 else 1)

theorem J_opp (ξ : CoefficientSpace) (w : W) : J ξ w = jsign w * conj (ξ (opp w)) := by
  rcases w with ⟨a, b, c⟩ | ⟨a, s, d⟩ <;> rfl

theorem js_certified (w : W) : EnclosesReal (js w) (jsign w).re ∧ (jsign w).im = 0 := by
  change Pure (js w) (jsign w)
  rcases w with ⟨a, b, c⟩ | ⟨a, s, d⟩
  · exact ((Pure.sign_certified a).neg.mul (Pure.sign_certified b)).mul (Pure.sign_certified c)
  · apply (Pure.sign_certified a).neg.mul
    split
    · exact Pure.one.neg
    · exact Pure.one

/-!
# Certified quadratic inequalities

Interpret the tag indices as the coordinates of `ξ` (real and imaginary).
Transfer the PSD checks to explicit quadratic inequalities.
-/

theorem injective_idx : Function.Injective idx := by
  rintro (⟨a, b, c⟩ | ⟨a, s, d⟩) (⟨a', b', c'⟩ | ⟨a', s', d'⟩) h <;>
    simp [idx] at h ⊢ <;> omega

theorem idx_lt_twenty (w : W) : idx w < 20 := by
  rcases w with ⟨a, b, c⟩ | ⟨a, s, d⟩ <;> simp only [idx] <;> omega

def coords (ξ : CoefficientSpace) (n : Nat) : ℝ :=
  if n < 20 then (ξ (Function.invFun idx n)).re else (ξ (Function.invFun idx (n-20))).im

theorem coord_sq (ξ : CoefficientSpace) (n : Nat) : (coords ξ n)^2 ≤ normSq ξ := by
  have h (w : W) : (ξ w).re^2 ≤ normSq ξ ∧ (ξ w).im^2 ≤ normSq ξ := by
    have hw : (ξ w).normSq ≤ normSq ξ := Finset.single_le_sum
      (f := fun i => (ξ i).normSq) (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ w)
    rw [Complex.normSq_apply] at hw
    constructor <;> linarith [sq_nonneg (ξ w).re, sq_nonneg (ξ w).im]
  unfold coords
  split
  · exact (h _).1
  · exact (h _).2

namespace Eval

variable {v : Nat → Nat → ℝ}

theorem sum₂_certified {p : Fin 2 → Form} {x : Fin 2 → ℝ} (h : ∀ i, Eval v (p i) (x i)) :
    Eval v (sum₂ p) (∑ i, x i) := by rw [Fin.sum_univ_two]; exact (h 0).add (h 1)

theorem sum₃_certified {p : Fin 3 → Form} {x : Fin 3 → ℝ} (h : ∀ i, Eval v (p i) (x i)) :
    Eval v (sum₃ p) (∑ i, x i) := by
  rw [Fin.sum_univ_three, add_assoc]
  exact (h 0).add ((h 1).add (h 2))

theorem sumW_certified {p : W → Form} {x : W → ℝ} (h : ∀ i, Eval v (p i) (x i)) :
    Eval v (sumW p) (∑ i, x i) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, sumW]
  apply add
  · exact sum₂_certified fun _ => sum₂_certified fun _ => sum₂_certified fun _ => h _
  · exact sum₂_certified fun _ => sum₃_certified fun _ => sum₂_certified fun _ => h _

theorem sumA_certified {p : A → Form} {x : A → ℝ} (h : ∀ i, Eval v (p i) (x i)) :
    Eval v (sumA p) (∑ i, x i) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
  apply add
  · exact sum₃_certified fun _ => sum₃_certified fun _ => h _
  · exact h _

abbrev PairEval (v : Nat → Nat → ℝ) (pr pi : Form) (z : ℂ) :=
  Eval v pr z.re ∧ Eval v pi z.im

theorem pairing_certified {p : W → ComplexInterval} {qr qi : W → Form} {x y : CoefficientSpace}
    (h : ∀ i, EnclosesComplex (p i) (x i)) (k : ∀ i, PairEval v (qr i) (qi i) (y i)) :
    PairEval v (conjDotR p qr qi) (conjDotI p qr qi) (pairing x y) := by
  simp only [PairEval, pairing, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  constructor
  · exact sumW_certified fun i => ((k i).1.smul (h i).1).add ((k i).2.smul (h i).2)
  · exact sumW_certified fun i => ((k i).2.smul (h i).1).add ((k i).1.smul (h i).2).neg

abbrev coordinateWeights (ξ : CoefficientSpace) := fun i (_ : Nat) => coords ξ i

theorem x_certified (ξ : CoefficientSpace) (w : W) : PairEval (coordinateWeights ξ) (xr w) (xi w) (ξ w) := by
  have hi := Function.leftInverse_invFun injective_idx w
  constructor
  · rw [show (ξ w).re = coords ξ (idx w) from by simp [coords, idx_lt_twenty, hi]]
    exact linear _ _
  · rw [show (ξ w).im = coords ξ (20 + idx w) from by simp [coords, hi]]
    exact linear _ _

theorem xj_certified (ξ : CoefficientSpace) (w : W) : PairEval (coordinateWeights ξ) (xjr w) (xji w) (J ξ w) := by
  rw [J_opp]
  simp only [PairEval, Complex.mul_re, Complex.mul_im, (js_certified w).2, zero_mul, sub_zero,
    add_zero, Complex.conj_re, Complex.conj_im]
  exact ⟨(x_certified ξ _).1.smul (js_certified w).1, (x_certified ξ _).2.neg.smul (js_certified w).1⟩

theorem sq_certified {r i : Form} {z : ℂ} {u : Nat → ℝ}
    (h : PairEval (fun j _ => u j) r i z) :
    Quad u (r.sq.add i.sq) z.normSq := by
  rw [Complex.normSq_apply, ← pow_two, ← pow_two]
  exact add (sq h.1) (sq h.2)

theorem xSq_certified (ξ : CoefficientSpace) (w : W) : Quad (coords ξ) (xSq w) (ξ w).normSq :=
  sq_certified (x_certified ξ w)

theorem reserve_certified : EnclosesReal reserve (15/4) := by
  norm_num [reserve, EnclosesReal, Covers, denominator]

theorem cint_certified (n : Int) : EnclosesReal (cint n) n := by
  cases n with
  | ofNat n =>
      rw [cint]
      simpa using EnclosesReal.cnat n
  | negSucc n =>
      rw [cint]
      simpa using (EnclosesReal.cnat (n+1)).neg

theorem diag_certified (s : Center) (w : W) :
    EnclosesReal (diagonal s w) (2*((grade s w : ℝ)-1)+8*(tilt s w : ℝ) - 15/4) := by
  have h := (cint_certified (2*(grade s w-1)+8*tilt s w)).add reserve_certified.neg
  push_cast at h
  exact h

end Eval

@[expose] public def linm (s : Center) (ξ : CoefficientSpace) (i : A) : ℝ :=
  2*(pairing (response s i) ξ).re

@[expose] public def tang (s : Center) (ξ : CoefficientSpace) (i : A) : ℝ :=
  (pairing (response s i) ξ).im

@[expose] public def linn₂ (s : Center) (ξ : CoefficientSpace) (i : A) : ℝ :=
  4*(pairing (response s i) (J ξ)).normSq

@[expose] public def weight (i : A) : ℝ := if isB i then 1 else 256

theorem dm_certified (s : Center) (ξ : CoefficientSpace) (i : A) :
    Quad (coords ξ) (dmHalfSq (acted (gen i) (center s))) ((linm s ξ i)^2/4) := by
  rw [linm, show (2*(pairing (response s i) ξ).re)^2/4 =
    (pairing (response s i) ξ).re^2 by ring]
  exact Eval.sq (Eval.pairing_certified (response_certified s i) (Eval.x_certified ξ)).1

theorem tang_certified (s : Center) (ξ : CoefficientSpace) (i : A) :
    Quad (coords ξ) (tangentSq (acted (gen i) (center s))) ((tang s ξ i)^2) :=
  Eval.sq (Eval.pairing_certified (response_certified s i) (Eval.x_certified ξ)).2

theorem dn_certified (s : Center) (ξ : CoefficientSpace) (i : A) :
    Quad (coords ξ) (dnHalfSq (acted (gen i) (center s))) (linn₂ s ξ i/4) := by
  rw [linn₂, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact Eval.sq_certified (Eval.pairing_certified (response_certified s i) (Eval.xj_certified ξ))

theorem weight_certified (i : A) :
    EnclosesReal (cnat (if isB i then 4 else 1024)) (4 * weight i) := by
  unfold weight
  split
  · norm_num
    simpa using EnclosesReal.cnat 4
  · norm_num
    simpa using EnclosesReal.cnat 1024

theorem base_lower (s : Center) (ξ : CoefficientSpace) :
    59/16 * normSq ξ ≤
      (∑ w, (2*((grade s w : ℝ)-1)+8*(tilt s w : ℝ)) * (ξ w).normSq) +
      ∑ i, (weight i*(linm s ξ i)^2 + (256*(tang s ξ i)^2 + 256*linn₂ s ξ i)) := by
  let diag := ∑ w,
    (2*((grade s w : ℝ)-1)+8*(tilt s w : ℝ)-15/4) * (ξ w).normSq
  let pen := ∑ i,
    (weight i*(linm s ξ i)^2 + (256*(tang s ξ i)^2 + 256*linn₂ s ξ i))
  have he : Quad (coords ξ) (base s) (diag + pen) := by
    unfold base
    apply Eval.add
    · exact Eval.sumW_certified fun w => Eval.smul (Eval.xSq_certified ξ w) (Eval.diag_certified s w)
    · apply Eval.sumA_certified
      intro i
      convert Eval.add (Eval.smul (dm_certified s ξ i) (weight_certified i))
        (Eval.add (Eval.smul (tang_certified s ξ i) (EnclosesReal.cnat 256))
          (Eval.smul (dn_certified s ξ i) (EnclosesReal.cnat 1024))) using 1
      push_cast
      ring

  have hw := Eval.lower he (base_cert s) (coord_sq ξ)
  have hd : diag =
      (∑ w, (2*((grade s w : ℝ)-1)+8*(tilt s w : ℝ)) * (ξ w).normSq) - 15/4 * normSq ξ := by
    rw [normSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => sub_mul _ _ _
  rw [hd] at hw
  unfold pen at hw
  linarith only [hw]

theorem sharp_lower (ξ : CoefficientSpace) :
    59/16 * normSq ξ ≤
    ∑ i, (256*((linm .reg ξ i)^2/4 + (tang .reg ξ i)^2) + weight i*linn₂ .reg ξ i) := by
  let pen := ∑ i, (256*((linm .reg ξ i)^2/4 + (tang .reg ξ i)^2) + weight i*linn₂ .reg ξ i)
  have he : Quad (coords ξ) sharp (pen + -(15/4)*normSq ξ) := by
    unfold sharp
    apply Eval.add
    · apply Eval.sumA_certified
      intro i
      convert Eval.add (Eval.smul (Eval.add (dm_certified .reg ξ i) (tang_certified .reg ξ i)) (EnclosesReal.cnat 256))
          (Eval.smul (dn_certified .reg ξ i) (weight_certified i)) using 1
      rfl
      push_cast
      ring
    · exact Eval.smul (Eval.sumW_certified (Eval.xSq_certified ξ)) Eval.reserve_certified.neg
  have hw := Eval.lower he sharp_cert (coord_sq ξ)
  unfold pen at hw
  linarith only [hw]

/-!
# The stabilizer tilt

In `base_lower`, `tilt` is a quadratic adjustment positive on the moving
quaternionic line S' in the manuscript and negative on the other moving
weight lines. It is dominated by the length of the stabilizer moment. We sum
the triangle inequalities by testing against the direction of the S'
moment.
-/

theorem stab_opp (s : Center) : ∀ w, stab s (opp w) = -stab s w := by
  cases s <;> decide
theorem tilt_opp (s : Center) : ∀ w, tilt s (opp w) = tilt s w := by
  cases s <;> decide
theorem twice : ∀ w, opp (opp w) = w := by decide

theorem moving (s : Center) :
    ∃ baseWt, ∀ w, tilt s w = -(((stab s w).natAbs : Int)) ∨
      (tilt s w = ((stab s w).natAbs : Int) ∧ (w = baseWt ∨ opp w = baseWt)) := by
  cases s
  · exact ⟨.inr (0, 0, 0), by decide⟩
  · exact ⟨.inr (0, 0, 1), by decide⟩
  · exact ⟨.inr (0, 0, 0), by decide⟩

theorem jsign_prop (w : W) : (jsign w).normSq = 1 ∧ jsign (opp w) = -jsign w := by
  rcases w with ⟨i, j, k⟩ | ⟨i, j, k⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [jsign, sign, opp]

abbrev Triple := WithLp 2 (ℝ × ℂ)

@[expose] public def diagSpin (f : W → ℤ) (ξ : CoefficientSpace) : CoefficientSpace := fun w => f w * ξ w

theorem diagRe (f : W → ℤ) (ξ : CoefficientSpace) (w : W) :
    (conj (ξ w) * diagSpin f ξ w).re = f w * (ξ w).normSq := by
  simp [diagSpin, Complex.normSq_apply]; ring

theorem pairing_diag (f : W → ℤ) (ξ : CoefficientSpace) :
    (pairing ξ (diagSpin f ξ)).re = ∑ w, f w * (ξ w).normSq := by
  simp only [pairing, Complex.re_sum, diagRe]

def terms (s : Center) (ξ : CoefficientSpace) (w : W) : Triple := WithLp.toLp 2
  (stab s w * (ξ w).normSq, conj (J ξ w) * diagSpin (stab s) ξ w)

theorem norm_terms (s : Center) (ξ : CoefficientSpace) (w : W) :
    ‖terms s ξ w + terms s ξ (opp w)‖ =
    (stab s w).natAbs * ((ξ w).normSq + (ξ (opp w)).normSq) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, Complex.sq_norm, Real.norm_eq_abs, sq_abs]

  have h₁ : (terms s ξ w + terms s ξ (opp w)).fst =
      stab s w * ((ξ w).normSq - (ξ (opp w)).normSq) := by
    simp [terms, WithLp.fst, stab_opp]; ring
  have h₂ : (terms s ξ w + terms s ξ (opp w)).snd =
      2 * conj (jsign w) * stab s w * ξ w * ξ (opp w) := by
    simp [terms, WithLp.snd, diagSpin, J_opp, twice, (jsign_prop w).2, stab_opp]
    ring
  rw [h₁, h₂, mul_pow ((stab s w).natAbs : ℝ)]
  simp [(jsign_prop w).1]

  ring

@[expose] public def stabNorm (s : Center) (ξ : CoefficientSpace) : ℝ :=
  Real.sqrt ((pairing ξ (diagSpin (stab s) ξ)).re^2 +
    (omega ξ (diagSpin (stab s) ξ)).normSq)

theorem norm_sum (s : Center) (ξ : CoefficientSpace) :
    ‖∑ w : W, terms s ξ w‖ = stabNorm s ξ := by
  rw [stabNorm, pairing_diag, WithLp.prod_norm_eq_of_L2, Complex.sq_norm, Real.norm_eq_abs, sq_abs]
  simp only [terms, ← WithLp.toLp_sum, WithLp.fst, WithLp.snd]
  simp only [Prod.fst_sum, Prod.snd_sum, omega, pairing]

theorem sum_pair (x : W → ℝ) :
    ∑ w, (x w + x (opp w)) = 2 * ∑ w, x w := by
  have h : ∑ w, x (opp w) = ∑ w, x w := Equiv.sum_comp ⟨opp, opp, twice, twice⟩ x
  rw [Finset.sum_add_distrib, h, two_mul]

theorem tilt_bound (s : Center) (ξ : CoefficientSpace) :
    ∑ w, tilt s w * (ξ w).normSq ≤ stabNorm s ξ := by
  obtain ⟨b, hb⟩ := moving s
  obtain ⟨g, hg, hb'⟩ := exists_dual_vector' ℝ (terms s ξ b + terms s ξ (opp b))
  have hn (x : Triple) : |g x| ≤ ‖x‖ := by
    simpa [hg] using g.le_opNorm x
  rw [← norm_sum]
  refine le_trans ?_ (le_trans (le_abs_self _) (hn _))
  rw [map_sum]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [← sum_pair, ← sum_pair]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← map_add, tilt_opp, ← mul_add]
  rcases hb w with h | ⟨h, h'⟩
  · apply le_trans _ (abs_le.mp (hn _)).1
    rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, norm_terms]
  · rw [h, Int.cast_natCast, ← norm_terms]
    rcases h' with rfl | rfl
    · simpa using hb'.symm.le
    · rw [add_comm]
      rw [twice] at hb'
      simpa using hb'.symm.le

/-- Main Hessian inequality at any of the three centers. Hypothesis denotes
real normal slice. -/
public theorem baseEstimate (s : Center) (ξ : CoefficientSpace) (hn : ∀ i, tang s ξ i = 0) :
    3 * normSq ξ ≤
      2*((pairing ξ (diagSpin (grade s) ξ)).re - normSq ξ) +
      (∑ i, (weight i*(linm s ξ i)^2 + 256*linn₂ s ξ i)) +
      8*stabNorm s ξ := by
  have h := base_lower s ξ
  simp only [hn, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
  have ht := tilt_bound s ξ
  rw [pairing_diag]
  have hre :
      (∑ w, (2*((grade s w : ℝ)-1)+8*(tilt s w : ℝ)) * (ξ w).normSq) =
      2*((∑ w, grade s w * (ξ w).normSq) - normSq ξ) +
      8 * (∑ w, tilt s w * (ξ w).normSq) := by
    rw [normSq, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hre] at h
  have hp : 0 ≤ normSq ξ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith only [h, ht, hp]

/-- Coercive bound on normal slice to the complex gauge orbit. -/
public theorem sharpEstimate (ξ : CoefficientSpace) (hn : ∀ i, pairing (response .reg i) ξ = 0) :
    59/16 * normSq ξ ≤ ∑ i, weight i*linn₂ .reg ξ i := by
  simpa [linm, tang, hn] using sharp_lower ξ

end Yamabe.Monopole.Calibration.Hessian
end

end OAI
