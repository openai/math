module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Roll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Pad

/-!
# Degree expenditure through lattice updating
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}

def debit (A : R.Bundle) (X : A.Cut) : ℝ := A.deg - A.rd X

abbrev owes (e : SeedExpr D A) (i) := debit _ (s.draw Z e i)

abbrev paid (e : SeedExpr D A) (i) := (out t C Z A).Rational (s.draw Z e i)

theorem paid_pad {B : R.N} (p : Pad (R.ofN A) (R.ofN B)) (hp : p.rank = 1)
    (e : SeedExpr D A) :
    ∀ᶠ i in s.F, s.paid Z e i →
      s.paid Z (p.seed e) i ∧ s.owes Z (p.seed e) i = s.owes Z e i := by
  unfold paid owes debit
  let q := p.out t C Z
  have hq : q.rank = 1 := hp
  filter_upwards [s.draw_pad Z p e] with i eq h
  rw [← eq, q.rd_pad h, q.degree, hq, mul_one, mul_one]
  exact ⟨q.rational h, rfl⟩

omit [R.NeutralTensor] in
theorem debit_sub {E : R.Bundle} {X Y} (h : E.Rational X) (k : E.Rational Y) :
    debit E (X ⊓ Y) + debit E (X ⊔ Y) ≤ debit E X + debit E Y := by
  unfold debit
  linarith only [h.rd_super k]

theorem paid_toss (ha : (R.ofN A).rank = 1) (e : SeedExpr D A) :
    ∀ᶠ i in s.F, s.paid Z e i →
      (∀ b, s.paid Z (toss e b) i) ∧
      s.owes Z (toss e true) i + s.owes Z (toss e false) i ≤ 2 * s.owes Z e i := by
  filter_upwards [s.paid_pad Z (Pad.right A A) ha e, s.paid_pad Z (Pad.left A A) ha e]
    with i r l h
  obtain ⟨a,j⟩ := r h
  obtain ⟨b,k⟩ := l h
  constructor
  · rintro (_|_)
    · exact a.sup b
    · exact a.inf b
  · exact (debit_sub a b).trans (by rw [two_mul]; exact add_le_add j.le k.le)

open Cardinal

theorem countableFilter : CountableInterFilter s.F :=
  CardinalInterFilter.toCountableInterFilter _ (aleph0_lt_continuum.trans (Order.lt_succ 𝔠))

theorem print_bill {W : R.N} (p : Press C W) (e : SeedExpr D C) :
    ∀ᶠ i in s.F, s.paid Z e i →
      (∀ w, s.paid Z (printSeed p e w) i) ∧ s.owes Z (printSeed p e []) i = s.owes Z e i ∧
      (∀ w, s.owes Z (printSeed p e (true :: w)) i + s.owes Z (printSeed p e (false :: w)) i ≤
        2 * s.owes Z (printSeed p e w) i) := by
  have := s.countableFilter
  have h := eventually_countable_forall.mpr fun w =>
    s.paid_toss Z (stack_mass s.one _) (roll e w)
  have k := eventually_countable_forall.mpr fun w =>
    s.paid_pad Z (p.pad _) (p.small _) (roll e w)
  filter_upwards [h,k] with i h k he
  have hr (w) : s.paid Z (roll e w) i := by
    induction w with
    | nil => exact he
    | cons b w ih => exact (h w ih).1 b
  have eq (w) : s.owes Z (printSeed p e w) i = s.owes Z (roll e w) i := (k w (hr w)).2
  refine ⟨fun w => (k w (hr w)).1, eq [], fun w => ?_⟩
  rw [eq, eq, eq]
  exact (h w (hr w)).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
