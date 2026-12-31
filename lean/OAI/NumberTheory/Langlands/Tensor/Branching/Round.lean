module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Support
public import OAI.NumberTheory.Langlands.Tensor.Branching.Wire
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Nonzero tests and budget rounds

A round compares the global price with a finite family of local prices,
with prescribed tariffs, weights and normalized cost function. In the
defective variant, only the global metric must be realized.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

/-- The monoid of nonzero tests. -/
def active (X K : Type) [Field K] : Submonoid (Test X K) where
  carrier := {x | x ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

abbrev Ticket (X K : Type) [Field K] := ↥(active X K)

variable {X Y K : Type} [Field K] {τ : Tariff K} {q : Price X K}

def Ticket.map (f : X → Y) (x : Ticket X K) : Ticket Y K :=
  ⟨Test.relabel f x.val, mt (Test.relabel_eq_zero _ _).mp x.property⟩

def Deck.roll {ι : Type} (d : Deck ι) (f : Fold ι X Y) (x : Ticket X K) :
    Ticket Y K :=
  ⟨_, d.twist_ne_zero f x.property⟩

def value (q : Price X K) (x : Ticket X K) : ℝ :=
  (q x.val).unbotD 0

theorem value_map (q : Price Y K) (f : X → Y) (x) :
    value q (x.map f) = value (q.along f) x := by
  rw [value,value,along_relabel]; rfl

theorem value_cast (hq : q.Law τ) (x) : q x.val = ↑(value q x) := by
  have h := mt hq.bot.mp x.property
  rw [value]
  cases e : q x.val
  · exact (h e).elim
  · rfl

theorem value_mul (hq : q.Law τ) (x y) :
    value q (x*y) = value q x + value q y := by
  apply WithBot.coe_eq_coe.mp
  rw [WithBot.coe_add,←value_cast hq,←value_cast hq,←value_cast hq]
  exact hq.mul _ _

theorem value_pow (hq : q.Law τ) (x) (n : ℕ) :
    value q (x^n) = n * value q x := by
  apply WithBot.coe_eq_coe.mp
  rw [WithBot.coe_mul,←value_cast hq,←value_cast hq,WithBot.coe_natCast]
  exact hq.pow _ _

theorem continuous_value {T : Type} [TopologicalSpace T] {p : T → Price X K}
    (hp : Continuous p) (hl : ∀ t, (p t).Law τ) (x) :
    Continuous (fun t => value (p t) x) := by
  apply WithBot.isEmbedding_coe.continuous_iff.mpr
  simpa only [Function.comp_def, ←value_cast (hl _)] using (continuous_price x.val).comp hp

/-- Log vector cost, before removing bot. -/
def gross (τ : Tariff K) : Price X K :=
  Test.lift (fun _ t => τ.vec t)
    (by intros; rename_i f h; exact τ.vec_pad _ h.injective h.coeff h.zero)

def fee (τ : Tariff K) (x : Ticket X K) := value (gross τ) x

theorem gross_mk (τ : Tariff K) {α : Type} [Finite α] (A : Format X α) (t) :
    gross τ (Test.mk A t) = τ.vec t :=
  Test.lift_mk ..

variable (τ) in
theorem fee_cast (x : Ticket X K) : gross τ x.val = ↑(fee τ x) := by
  have h : ∀ z : Test X K, gross τ z = ⊥ → z = 0 := by
    intro z
    induction z using Test.ind with | _ A t =>
    simp [gross_mk]
  rw [fee,value]
  cases e : gross τ x.val
  · exact (x.property (h _ e)).elim
  · rfl

variable (τ) in
theorem fee_mul (x y : Ticket X K) :
    fee τ (x*y) = fee τ x + fee τ y := by
  apply WithBot.coe_eq_coe.mp
  rw [WithBot.coe_add, ←fee_cast,←fee_cast,←fee_cast]
  change gross τ (x.val*y.val) = _
  induction x.val using Test.ind with | _ A t =>
  induction y.val using Test.ind with | _ B u =>
  rw [Test.mk_mul,gross_mk,gross_mk,gross_mk,τ.vec_outer]

variable (τ) in
theorem fee_pow (x : Ticket X K) (n : ℕ) :
    fee τ (x^n) = n * fee τ x := by
  induction n with
  | zero =>
    simp
    have h := fee_mul τ x 1
    rw [mul_one] at h
    linarith
  | succ n ih => rw [pow_succ,fee_mul,ih,Nat.cast_succ,add_mul,one_mul]

variable (τ) in
theorem fee_map (x : Ticket X K) (f : X → Y) : fee τ (x.map f) = fee τ x := by
  apply WithBot.coe_eq_coe.mp
  rw [←fee_cast,←fee_cast]
  change gross τ (Test.relabel f x.val) = _
  induction x.val using Test.ind with | _ A t =>
  rw [Test.relabel_mk,gross_mk,gross_mk]

variable (τ) in
theorem fee_roll {ι : Type} (d : Deck ι) (f : Fold ι X Y) (x : Ticket X K) :
    fee τ (d.roll f x) =
      τ.side * Real.log (Fintype.card d.Letter) + d.mass * fee τ x := by
  apply WithBot.coe_eq_coe.mp
  rw [WithBot.coe_add,Deck.mass,←nsmul_eq_mul,WithBot.coe_nsmul,←fee_cast,←fee_cast]
  change gross τ (d.twist f x.val) = _
  induction x.val using Test.ind with | _ A t =>
  rw [d.twist_mk,gross_mk,gross_mk,d.entries_vec]

theorem fee_wire (hna : τ.side = 0) (x y : X) :
    fee τ (⟨wire x y,wire_ne_zero x y⟩ : Ticket X K) = 0 := by
  apply WithBot.coe_eq_coe.mp
  rw [←fee_cast]
  change gross τ (Test.mk _ _) = _
  rw [gross_mk,τ.vec_eq,hna,soft_const le_rfl,zero_mul,τ.charge_one,zero_add]

structure Round (K : Type) [Field K] where
  Place : Type
  [fin : Fintype Place]
  tariff : Place → Tariff K
  na : ∀ i, (tariff i).side = 0
  weight : Place → ℝ
  pos : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1
  cost : {X : Type} → Ticket X K → ℝ
  cost_mul : ∀ {X : Type} (x y : Ticket X K), cost (x*y) = cost x + cost y
  cost_map : ∀ {X Y : Type} (f : X → Y) (x), cost (x.map f) = cost x
  overhead : ℝ
  nonneg : 0 ≤ overhead
  cost_roll : ∀ {X Y ι : Type} [Fintype ι] (d : Deck ι) (f : Fold ι X Y) (x),
    cost (d.roll f x) ≤ d.mass * cost x + overhead * d.err

attribute [instance] Round.fin

variable (R : Round K)

theorem Round.cost_pow (x : Ticket X K) (n : ℕ) :
    R.cost (x^n) = n * R.cost x := by
  induction n with
  | zero =>
    simp
    have h := R.cost_mul x 1
    rw [mul_one] at h
    linarith
  | succ n ih => rw [pow_succ, R.cost_mul,ih,Nat.cast_succ,add_mul,one_mul]

def deficit (p q : Price X K) (τ : Tariff K) (x : Ticket X K) :=
  value p x - (value q x - fee τ x)

structure Local (p : Price X K) (τ : Tariff K) (q : Price X K) : Prop where
  law : q.Law τ
  dominated : ∀ x, 0 ≤ deficit p q τ x

def Round.Budget (p : Price X K) : Prop :=
  ∀ x, ∃ q : R.Place → Price X K, (∀ i, Local p (R.tariff i) (q i)) ∧
    ∑ i, R.weight i * deficit p (q i) (R.tariff i) x ≤ R.cost x

theorem Local.gap_le {p : Price X K} (hq : Local p τ q) (hp : p.Law .trivial)
    (hna : τ.side = 0) (x y : X) : q.gap τ x y ≤ p.gap .trivial x y := by
  let w : Ticket X K := ⟨wire x y,wire_ne_zero x y⟩
  have h := hq.dominated w
  rw [deficit, fee_wire hna,sub_zero,sub_nonneg,← WithBot.coe_le_coe,
    ← value_cast hp, ←value_cast hq.law] at h
  change q (wire x y) ≤ p (wire x y) at h
  rw [price_wire _ _ hq.law hna,price_wire _ _ hp rfl,WithBot.coe_le_coe] at h
  exact (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h

end OAI.NumberTheory.Langlands.Tensor.Branching
