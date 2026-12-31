module

import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Calm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Choice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Charge


/-!
# Accounting by profile prefixes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {v : ℝ} {C : R.Bundle}

local notation:max "S" => l.slots.slot v f
local notation:max "T" => C.tensor (l.slots.slot v f)
local notation:max "F" => flag l i f v
local notation:max "D" => AF.sub (tLeft C.gen)
local notation:max "gr" => grade l i f v C
local notation:max "cy" => cyl l i f v C
local notation:max "dom" => Steps l f

namespace Test

variable {h : ℝ} {X : (C.tensor (l.slots.slot v f)).Cut} {Y Z : TimeGroup G → C.Cut}
variable (s : Test l i f v C X Y Z h)

variable (rx : (C.tensor (l.slots.slot v f)).Rational X) (g : TimeGroup G → ℝ) (n ε : ℝ)

local notation:max "W" a:arg => X ⊓ D (F a)

def pot (_ : Test l i f v C X Y Z h) (g : TimeGroup G → ℝ) (n ε : ℝ) (a : Profile G) : ℝ :=
  h * (S).rd (F a) + n * (h * rk (F a) - rk (W a)) -
    (T).rd (W a) - t.mult * (charge g a + ε * a.mass)

include rx
variable [Ambient R]

theorem conclude (ok : ∀ ε : ℝ, 0 < ε → s.pot g n ε f ≤ s.pot g n ε 0) :
    (T).d X ≤ ((bill l f v h g + n * (h * (S).rank - rk X) : ℝ) : EReal) := by
  rw [← rx.coe_rd, EReal.coe_le_coe_iff]
  suffices main : (T).rd X ≤
      h * (S).deg + n * (h * (S).rank - rk X) + t.mult * (charge g f + 0*f.mass) by
    unfold bill
    unfold charge at main
    linarith only [main]

  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
    ((((tendsto_id.mul_const _).const_add _).const_mul _).const_add _))
    (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  dsimp only [id]
  have k := ok ε hε
  rw [pot, pot, s.start_flag, s.end_flag, AF.sub_top, AF.sub_bot,
    inf_top_eq, inf_bot_eq, charge_zero, Profile.mass_zero, Bundle.rd_bot, Bundle.rd_bot,
    Bundle.rd_top, Sb.rk_bot, Sb.rk_bot,
    show rk (⊤ : (S).Cut) = (S).rank from Sb.rk_top _] at k
  linarith only [k]


variable [TiltAPI]
variable {g} (hg : ContinuousOn g (tsupport f)) {ε}
include hg

/-- On thin steps the potential rises at most by h times the put bound.
Or, in the tight case, doesn't rise at all. -/
theorem edge {z} (hz : z ∈ tsupport f) (hε : 0 < ε) {τ m : ℝ} (hm : 0 < m)
    (M : Margin C (Y z) (Z z) h (g z + ε/3) τ m) :
    ∀ᶠ j in Profile.edge dom z, ∀ c,
      ((rk X = h * (S).rank ∧ c = 0) ∨ LowStrike S (F j.2) (F j.1) (τ-n) c) →
      s.pot g n ε j.2 - s.pot g n ε j.1 ≤ h*c := by
  have he : 0 < ε/3 := by positivity
  filter_upwards [Profile.edge_valid dom z, charge_edge hg dom hz he,
    s.small z hz _ (div_pos he hm)] with j vj k error c choice
  rcases j with ⟨a,b⟩
  dsimp only at *
  obtain ⟨ha,hb,ab⟩ := vj
  rw [← mul_div_assoc, le_div_iff₀' hm] at error
  have k := mul_le_mul_of_nonneg_left (k hb.2) s.positive.le
  have r := rx.inf ((Desk.rat (i:=i) (v:=v) ha).left_cyl C)
  have d := (Desk.rat (i:=i) (v:=v) hb).left_cyl C
  have rg : (T).Rational (gr X a b) := r.sup d
  have e := M.choice hm.le (s.cap ha hb ab) rg
    (choice.imp_left fun ⟨p,q⟩ => ⟨s.tight ha hb ab p, q⟩)

  have le := (tLeft C.gen).sub_mono (s.anti (v:=v) ab)
  have u := r.rd_super d
  rw [inf_assoc, inf_eq_right.mpr le, show W a ⊔ D (F b) = gr X a b from rfl] at u
  have gdiff : rk (gr X a b) - rk (D (F b)) = rk (W a) - rk (W b) := rk_grCut_sub le _
  rw [gdiff, s.span ha hb ab] at e
  rw [Profile.mass_sub_of_le ab] at error e k
  unfold cyl at error
  rw [pot, pot, s.rank_flag ha, s.rank_flag hb]
  linarith only [k, error, u, e]

end Test

theorem Desk.balanced [Ambient R] [TiltAPI] (d : Desk l i f) : Exact l i f v C := by
  intro X Y Z h small nonneg rb
  let s : Test l i f v C X Y Z h := ⟨d, nonneg, rb, small⟩
  refine ⟨s.rank_le, fun e g hg k => ?_⟩
  by_cases rx : (T).Rational X
  swap
  · rw [Bundle.d_eq_bot.mpr rx]
    exact bot_le
  suffices main : ∀ ε : ℝ, 0 < ε → s.pot g 0 ε f ≤ s.pot g 0 ε 0 by
    simpa only [zero_mul, add_zero] using s.conclude rx g 0 main
  intro ε hε
  refine d.splits.induction_edge_on d.dom0 d.domf bot_le
    (fun a b => s.pot g 0 ε b ≤ s.pot g 0 ε a)
    le_rfl (fun _ _ _ _ _ _ _ _ p q => q.trans p) ?_
  rw [tsub_zero]
  intro z hz
  obtain ⟨_,_,hm,M⟩ := Margin.single (Y z) (rb z hz) (k z hz)
    (show 0 < ε/3 by positivity)
  filter_upwards [s.edge rx 0 hg hz hε hm M] with _ u
  exact sub_nonpos.mp ((u 0 (.inl ⟨e,rfl⟩)).trans_eq (mul_zero _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
