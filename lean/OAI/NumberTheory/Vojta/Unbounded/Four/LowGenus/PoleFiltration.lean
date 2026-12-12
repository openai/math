module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.OrderTheory

/-!
# Functions filtered by pole order at a single place

The cancellation lemma is very close to the proof in the independent
`FunctionField.RiemannSpace` (inside `step`, there used for the one-step dimension bound).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

/-- Regular off `O`, with at most a pole of order `n` there. -/
structure Below (O : Place F) (n : ℕ) (x : F) : Prop where
  bound : -(n:ℤ) ≤ O.ord x
  reg {P} : P ≠ O → P.Reg x

/-- Regular off `O`, with **exact** order `-n` there. -/
structure Leading (O : Place F) (n : ℕ) (x : F) : Prop extends Below O n x where
  ne : x ≠ 0
  ord : O.ord x = -(n:ℤ)

variable {O : Place F} {x y : F} {m n : ℕ}

lemma Below.zero : Below O n 0 := ⟨by simp, fun _ => Place.reg_zero _⟩

lemma below_iff : Below O n x ↔ x ∈ space (Finsupp.single O (n:ℤ)) := by
  classical
  constructor
  · intro h
    refine .inr fun P => ?_
    by_cases e : P = O
    · simpa only [e, Finsupp.single_eq_same] using h.bound
    · simpa only [Finsupp.single_eq_of_ne e, neg_zero] using h.reg e
  · rintro (rfl | h)
    · exact .zero
    exact ⟨by simpa using h O, fun {P} e => by simpa [Finsupp.single_eq_of_ne e] using h P⟩

lemma Below.mono (h : Below O m x) (le : m ≤ n) : Below O n x :=
  ⟨le_trans (neg_le_neg (Int.ofNat_le.mpr le)) h.bound, h.reg⟩

lemma Below.const (c : K) : Below O n (C c) := ⟨by simp, fun _ => Place.reg_algebraMap ..⟩

lemma Below.add (hx : Below O n x) (hy : Below O n y) : Below O n (x + y) :=
  below_iff.mpr (Submodule.add_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.sub (hx : Below O n x) (hy : Below O n y) : Below O n (x - y) :=
  below_iff.mpr (Submodule.sub_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.cmul (h : Below O n x) (c : K) : Below O n (C c * x) := by
  rw [← Algebra.smul_def, below_iff]
  exact Submodule.smul_mem _ c (below_iff.mp h)

lemma Below.mul (hx : Below O m x) (hy : Below O n y) : Below O (m+n) (x*y) := by
  by_cases e : x*y = 0
  · rw [e]; exact .zero
  obtain ⟨x0, y0⟩ := mul_ne_zero_iff.mp e
  refine ⟨?_, fun ne => Place.reg_mul _ (hx.reg ne) (hy.reg ne)⟩
  rw [O.ord_mul x0 y0, Nat.cast_add, neg_add]
  exact add_le_add hx.bound hy.bound

lemma Below.reg_all (h : Below O 0 x) (P : Place F) : P.Reg x := by
  by_cases e : P = O
  · rw [e]; simpa using h.bound
  · exact h.reg e

lemma Leading.mk' (ne : x ≠ 0) (e : O.ord x = -(n:ℤ))
    (reg : ∀ {P}, P ≠ O → P.Reg x) : Leading O n x :=
  ⟨⟨e.ge, reg⟩, ne, e⟩

lemma Leading.of_pos (e : O.ord x = -(n:ℤ)) (reg : ∀ {P}, P ≠ O → P.Reg x)
    (hn : 0 < n) : Leading O n x :=
  .mk' (O.ne_zero_of_ord_ne (by omega)) e reg

lemma Leading.one : Leading O 0 1 :=
  .mk' one_ne_zero (by simp) (fun _ => Place.reg_one _)

lemma Leading.mul (hx : Leading O m x) (hy : Leading O n y) : Leading O (m+n) (x*y) :=
  ⟨hx.toBelow.mul hy.toBelow, mul_ne_zero hx.ne hy.ne,
    by rw [O.ord_mul hx.ne hy.ne, Nat.cast_add, neg_add, hx.ord, hy.ord]⟩

lemma Leading.cmul (h : Leading O n x) {c : K} (hc : c ≠ 0) : Leading O n (C c * x) :=
  ⟨h.toBelow.cmul c, mul_ne_zero ((map_ne_zero C).mpr hc) h.ne,
    (O.ord_C_mul hc x).trans h.ord⟩

lemma Leading.pow (h : Leading O n x) (d : ℕ) : Leading O (d * n) (x ^ d) := by
  induction d with
  | zero => rw [zero_mul, pow_zero]; exact .one
  | succ d ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul h

lemma Leading.sub (hx : Leading O n x) (hy : Below O m y) (lt : m < n) :
    Leading O n (x - y) := by
  refine .of_pos ?_ (fun ne => Place.reg_sub _ (hx.reg ne) (hy.reg ne)) (by omega)
  have l : O.ord x < O.ord y := by have := hx.ord; have := hy.bound; omega
  exact (O.ord_sub_of_lt hx.ne l).trans hx.ord

lemma Leading.shift (hx : Leading O n x) (c : K) (hn : 0 < n) :
    Leading O n (x - C c) :=
  hx.sub (.const _) hn

lemma Leading.nonconstant (hx : Leading O n x) (hn : 0 < n) : Nonconstant x :=
  O.nonconstant_of_ord_ne (by rw [hx.ord]; omega)

lemma Leading.not_below (hx : Leading O (n+1) x) : ¬ Below O n x := by
  intro h
  have := hx.ord; have := h.bound; omega

lemma Below.drop (hx : Below O (n+1) x) (h : ¬ Leading O (n+1) x) : Below O n x := by
  refine ⟨?_, hx.reg⟩
  by_contra! lt
  exact h (.of_pos (by have := hx.bound; omega) hx.reg (by omega))

section
variable [PlaceTheory] [IsCurve F]

/-- Cancel a pole by subtracting a suitable multiple of a function of exact pole order. -/
lemma Below.cancel (hx : Below O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, Below O n (x - C c * y) := by
  have r : O.Reg (x/y) := by
    by_cases x0 : x = 0
    · simp [x0]
    rw [O.reg_div_iff x0 hy.ne, hy.ord]
    exact hx.bound
  obtain ⟨c, hc⟩ := PlaceTheory.residue O r
  refine ⟨c, (hx.sub (hy.toBelow.cmul c)).drop ?_⟩
  intro e
  rw [show x/y - C c = (x - C c * y)/y by rw [sub_div, mul_div_cancel_right₀ _ hy.ne],
    O.van_iff (div_ne_zero e.ne hy.ne), O.ord_div e.ne hy.ne, e.ord, hy.ord, sub_self] at hc
  exact lt_irrefl _ hc

lemma Leading.cancel (hx : Leading O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, c ≠ 0 ∧ Below O n (x - C c * y) := by
  obtain ⟨c, hc⟩ := hx.toBelow.cancel hy
  exact ⟨c, fun e => hx.not_below (by simpa [e] using hc), hc⟩

end

namespace Leading

variable [DivisorTheory] [IsCurve F]
open scoped IntermediateField

lemma poles_eq (h : Leading O n x) : poles x = Finsupp.single O (n:ℤ) :=
  poles_single_of_ord (Int.natCast_nonneg _) (below_iff.mp h.toBelow) h.ord

lemma of_poles (h : poles x = Finsupp.single O (n:ℤ)) (hn : 0 < n) :
    Leading O n x := by
  refine .of_pos ?_ ?_ hn
  · have e := poles_apply x O
    rw [h, Finsupp.single_eq_same] at e
    omega
  · intro P ne
    rw [← poles_apply_eq_zero, h, Finsupp.single_eq_of_ne ne]

lemma degree (h : Leading O n x) : fdeg x = n := by
  rw [fdeg, h.poles_eq, deg_single, Int.toNat_natCast]

lemma rank (h : Leading O n x) (hn : 0 < n) : Module.finrank K⟮x⟯ F = n := by
  rw [← (h.nonconstant hn).fdeg_eq, h.degree]

lemma of_degree (h : O.ord x ≤ -(n:ℤ)) (h' : fdeg x ≤ n) (hn : 0 < n) :
    Leading O n x := by
  have le : Finsupp.single O (n:ℤ) ≤ poles x := by
    rw [single_le_divisor (poles_nonneg x), poles_apply]
    omega
  refine of_poles (eq_of_le_of_deg_eq le (le_antisymm (deg_mono le) ?_)).symm hn
  rw [deg_poles, deg_single]
  exact_mod_cast h'

lemma exists_res (h : Leading O n x) (hn : 0 < n) (c : K) :
    ∃ P : Place F, P ≠ O ∧ P.res x = c := by
  obtain ⟨P, hp⟩ := (h.nonconstant hn).exists_value (some c)
  obtain ⟨reg, e⟩ := P.value_eq_some_iff.mp hp
  exact ⟨P, by rintro rfl; rw [Place.Reg, h.ord] at reg; omega, e⟩

lemma pos_of_res (h : Leading O n x) (hn : 0 < n)
    {P : Place F} (ne : P ≠ O) {c : K} (e : P.res x = c) :
    0 < P.ord (x - C c) :=
  (P.van_iff (h.shift c hn).ne).mp ((P.res_eq_iff (h.reg ne)).mp e)

lemma exhaust (h : Leading O n x) (hn : 0 < n) {P : Place F}
    (hp : n ≤ P.ord x) : Leading P n x⁻¹ :=
  of_degree (by rw [P.ord_inv]; exact neg_le_neg hp) (by rw [fdeg_inv, h.degree]) hn

omit [DivisorTheory] [IsCurve F] in
lemma unique_pole (h : Leading O n x) {P : Place F} (hp : P.ord x < 0) : P = O :=
  of_not_not fun ne => hp.not_ge (h.reg ne)

lemma injective_one (h : Leading O 1 x) {P Q : Place F}
    (p : P ≠ O) (q : Q ≠ O) (e : P.res x = Q.res x) : P = Q := by
  have t := h.shift (Q.res x) (by decide)
  have lp := h.pos_of_res (by decide) p e
  have lq := h.pos_of_res (by decide) q rfl
  exact (t.exhaust (by decide) (P := Q) (by omega)).unique_pole (by simpa)

end Leading

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
