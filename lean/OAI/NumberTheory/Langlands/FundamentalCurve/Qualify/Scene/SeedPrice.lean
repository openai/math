module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Rich
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.SensorCross
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair

/-!
# Initial cost of the seed word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


private lemma right {R : Arith} {A : R.Bundle} {X}
    (hx : A.Rational X) (S : R.Bundle) :
    (A.tensor S).Rational ((tRight _).sub X) ∧
    (A.tensor S).rd ((tRight _).sub X) =
      A.rd X * S.rank + S.deg * rk X := by
  rw [← Sb.tensor_top]
  exact ⟨hx.tensor S.rational_top, by
    rw [hx.rd_tensor S.rational_top, Bundle.rd_top, Sb.rk_top]; rfl⟩

private lemma deg {R : Arith} (A S : R.Bundle) :
    (A.tensor S).deg = A.deg * S.rank + S.deg * A.rank := by
  have h := A.rational_top.rd_tensor S.rational_top
  rw [Sb.top_tensor_top, Bundle.rd_top, Bundle.rd_top, Bundle.rd_top,
    Sb.rk_top, Sb.rk_top] at h
  exact h

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}


variable (s : Scene t C v) (Z : Gate L)

include s in
lemma out_deg : (out t C Z C).deg = (slot t Z).deg := by
  change ((glass C C).tensor _).deg = _
  rw [deg, s.glass_rank s.one,
    show (glass C C).deg = 0 from (R.neutral_ofN _).deg]
  ring

lemma from_floor {R' : Arith} {A : R'.Bundle} {X} {b : ℝ}
    (le : (b : EReal) ≤ A.d X) : A.Rational X ∧ b ≤ A.rd X := by
  have r : A.Rational X := (Bundle.d_ne_bot (A := A)).mp
    ((EReal.bot_lt_coe _).trans_le le).ne'
  exact ⟨r, by rwa [← EReal.coe_le_coe_iff, r.coe_rd]⟩

include s in
lemma cyl_floor {X} (hx : (R.ofN C).Rational X) (nn : 0 ≤ (slot t Z).deg) :
    (out t C Z C).Rational (cyl t C Z X) ∧
    (R.ofN C).rd X * (t.mult * Z.1.mass) ≤
      (out t C Z C).rd (cyl t C Z X) := by
  obtain ⟨r, d⟩ := right hx (R.ofN C)
  rw [s.one, (R.neutral_ofN C).deg, mul_one, zero_mul, add_zero] at d
  obtain ⟨r', d'⟩ := right r (slot t Z)
  rw [d, show (slot t Z).rank = t.mult * Z.1.mass from s.valid.rankS ..] at d'
  exact ⟨r', d'.ge.trans' (le_add_of_nonneg_right (mul_nonneg nn ((Sb.rk_bot _).ge.trans (rk_mono bot_le))))⟩

def startup (t : Tape P L) (Z : Gate L) (e : ProbeSeed D C) :=
  2 * (slot t Z).deg - (R.ofN C).rd e.X * (t.mult * Z.1.mass) -
    t.mult * Z.1.moment * (R.ofN C).rd e.Y

lemma seed_price {p} (hp : p ∈ t.uses) (I : Box L)
    (e : ProbeSeed D C)
    (hx : (R.ofN C).Rational e.X) (hy : (R.ofN C).Rational e.Y) :
    let Z := rich p I
    ∀ᶠ i in s.F, s.paid Z e.expr i ∧ s.owes Z e.expr i ≤ startup t Z e := by
  intro Z
  filter_upwards [s.price Z e.jet hy] with i hi
  obtain ⟨ry, dy⟩ := from_floor hi
  have nn := rich_deg s.valid hp I
  obtain ⟨rx, dx⟩ := s.cyl_floor Z hx nn
  refine ⟨rx.inf ry, ?_⟩
  have nn' := s.rich_out s.one hp (I := I) (rx.sup ry)
  have le := (le_add_of_nonneg_right nn').trans (debit_sub rx ry)
  refine le.trans ?_
  rw [debit, debit, s.out_deg, startup]
  have y : t.mult * Z.1.moment * (R.ofN C).rd e.Y ≤ bill t Z e.Y :=
    le_add_of_nonneg_left (mul_nonneg ((Sb.rk_bot _).ge.trans (rk_mono bot_le)) nn)
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
