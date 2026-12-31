module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Glazing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Depth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Yield
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.Sq.SqLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength

/-! # Evaluation shortage -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Cert

open CategoryTheory.Langlands

variable {k : Kit l m} {X : m.H.Bundle} (q : Cert k X)
variable {A B : Box L} {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

lemma size_pre :
    rk (q.pre ⊤) = R.rk q.here.M.obj := by
  rw [← q.here_hi, q.here.gen_hi, ← q.here.M.fiber_range]
  change R.rank _ = _
  rw [Bundle.rank_fiber, R.rk_range_of_monic q.here.sat.monic]

lemma size_jet (A : Box L) (w) (x) :
    rk (slotJet l m.sample A w q.C (q.pre x)) = A.mass * rk (q.pre x) := by
  have h := q.screen_gap A w x A.profile
  rwa [screen,(k.dark ..).profile,AF.sub_bot,gap,inf_bot_eq,rk_bot,sub_zero,
    inf_idem,Box.mass_profile] at h

lemma size_booth (A : Box L) (w) :
    rk (q.booth A w).gen.hi = A.mass * R.rk q.here.M.obj := by
  rw [booth_hi, size_jet, size_pre]

lemma prior_size (A : Box L) (hw : 0 ≤ w) :
    rk (q.sec w ⊤ ⊓ (q.C.gen ◁ₐ t.evG A w).ker) =
      R.capacity (w - A.mass) q.here.M.obj := by
  have j := k.sections.rk_prior hw (q.core ⊤) A.profile
  rw [Box.mass_profile,q.pre_top] at j
  change rk (q.sec w ⊤ ⊓ (tLeft q.C.gen).sub (l.kernel w A.profile)) =
    t.mult * _ at j
  rw [k.label.kernel_profile k.tape hw,(tLeft_exact _).sub_ker,k.mult,one_mul] at j
  exact j

lemma ev_image_size (A : Box L) (hw : 0 ≤ w) :
    rk (q.booth A w).gen.hi - rk ((q.C.gen ◁ₐ t.evG A w).push (q.sec w ⊤)) =
      q.here.M.dNeg (-(w - A.mass)) - q.here.M.dNeg (-w) := by
  have h : rk ((q.C.gen ◁ₐ t.evG A w).push (q.sec w ⊤)) +
      rk (q.sec w ⊤ ⊓ (q.C.gen ◁ₐ t.evG A w).ker) = rk (q.sec w ⊤) :=
    (len R.G).sb_push_add ..
  rw [q.prior_size A hw,q.rk_top hw] at h
  rw [size_booth,← Bundle.capacity_sub_chi,← Bundle.capacity_sub_chi]
  unfold Arith.chi
  linarith

omit [R.Ambient] in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.quot_rank_sub (X Y : R.Bundle)
    (f : Mor X.obj Y.obj) :
    R.rk f.range.quot = Y.rank - rk (X.map Y f).range := by
  rw [R.rk_quot, Y.rank_eq_rk, ← X.fiber_range]
  exact congrArg _ (Y.rank_fiber _).symm

lemma shortage (A : Box L) (hw : 0 ≤ w) :
    R.rk (q.ev w A.profile).range.quot ≤
      q.here.M.dNeg (-(w - A.mass)) - q.here.M.dNeg (-w) := by
  let r := (q.booth A w).gen
  have e (x) : (showpiece l X A w).rank - rk x = rk r.hi - rk (r.pull x) := by
    rw [r.rk_hi,r.rk_pull,add_sub_add_right_eq_sub]
    rfl
  rw [Bundle.quot_rank_sub (q.paper w) (showpiece l X A w), e,
    ← q.ev_image_size A hw]
  apply sub_le_sub_left
  apply rk_mono
  rw [← Mor.push_top]
  erw [(q.booth_ev A hw).gen.pull_push, Sq.pull_top, q.roll_hi hw, fiberLeft]
  exact le_sup_left

open Filter

lemma mild [HaveTapeDepth] (A : Box L) (hp : p ∈ t.uses) (hw : 0 ≤ w) :
    (showpiece l X A w).dNeg 0 ≤
      A.upperDepth p A.mass * q.here.M.dNeg (-(w - A.mass)) := by
  let v (n : ℕ) := w + (n : ℝ)*A.mass
  have e : v 0 = w := by simp [v]
  have step n : v (n+1) = v n + A.mass := by unfold v; push_cast; ring
  have vle n : v 0 ≤ v n := by
    rw [e]
    exact le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) A.mass_pos.le)
  have vt : Tendsto (fun n => -(v n - A.mass)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ (-A.mass)
       (tendsto_atTop_add_const_left _ w
        (tendsto_natCast_atTop_atTop.atTop_mul_const A.mass_pos)))
  rw [← e]
  apply Bundle.dNeg_telescope (fun n => showpiece l X A (v n)) _
    (A.upperDepth_nonneg p A.mass_pos.le) (Bundle.tendsto_dNeg _)
    (fun n x => q.improves A hp (vle n) x) _
    (fun n => q.here.M.dNeg (-(v n - A.mass))) _ (q.here.M.tendsto_dNeg.comp vt)
  · intro n
    have h : v n ≤ v (n+1) := by rw [step]; exact le_add_of_nonneg_right A.mass_pos.le
    have j := q.reverse A hp h 0
    rwa [zero_sub, show v (n+1) - v n = A.mass by rw [step]; ring] at j
  · intro n
    have h := hw.trans (e ▸ vle n)
    refine ⟨q.paper _, q.ev (v n) A.profile, (Bundle.dNeg_le_dAbs ..).trans_eq
      ((Bundle.neutral_iff_dAbs _).mp (q.neutral_paper h)), ?_⟩
    simpa only [step,add_sub_cancel_right] using q.shortage A h

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
