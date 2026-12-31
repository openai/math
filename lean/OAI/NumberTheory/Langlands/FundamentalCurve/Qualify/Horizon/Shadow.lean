module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Move
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Period
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CrossAlignment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Move three constraints disjoint modulo return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}
variable [LengthComplete R.G]

open Filter Set Multiplicative Profile
open scoped Topology

/-- Crossing law at width `logPrime p`. -/
def Aligns (l : t.Label G) (e : P.Eval p) (d : TimeGroup G) : Prop :=
  ∀ {b : ℝ}, 0 < b → ∀ {j : ℤ} {f g : Profile G}, Aligned p (d ^ j) b f g →
    e.gap (l.actual p (logPrime p) 0 b f) (l.actual p (logPrime p) 0 b g) = 0

/-- `g` fits in a return of a slab. -/
def fits (p : Nat.Primes) (r : TimeGroup G) (x c : ℝ) (g : Profile G) : Prop :=
  ∀ z : TimeGroup G, 0 < g (z * r) → time z ∈ Ioc x (x + logPrime p) ∧ g (z * r) ≤ c

variable (v : l.ValidAt p h) {e : P.Eval p} {d : TimeGroup G} (al : Aligns l e d)
  {x c : ℝ} (hc : c < 1)

omit [T2Space G] [SecondCountableTopology G] in
include v al hc in
private lemma shadow {j : ℤ} {g} (hg : fits p (d ^ j) x c g) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ f ≤ slab x (x + logPrime p) 1,
      move l e b f g ∧ ∀ z, 0 < f z → 0 < g (z * d ^ j) := by
  let r := d ^ j
  let y := x + time r
  have yr (z : TimeGroup G) (pos : 0 < g (z * r)) :
      time (z * r) ∈ Ioc y (y + logPrime p) := by
    obtain ⟨lo, hi⟩ := (hg z pos).1
    change y < time z + time r ∧ time z + time r ≤ y + _
    dsimp [y]
    exact ⟨by gcongr, by linarith⟩
  have shift : g ≤ slab y (y + logPrime p) 1 := by
    refine (le_slab zero_le_one).mpr ?_
    intro z
    nth_rw 1 2 3 [← inv_mul_cancel_right z r]
    exact fun pos => ⟨yr _ pos, (hg _ pos).2.trans hc.le⟩
  have wp := logPrime_pos p
  have cp := sub_pos.mpr hc
  have small : 0 < (1 - c) * (logPrime p * min (Real.exp x) (Real.exp y)) := by positivity
  have meas : MeasurableSet {z : TimeGroup G | 0 < g (z * r)} :=
    measurableSet_lt measurable_const (g.measurable.comp (continuous_id.mul continuous_const).measurable)
  filter_upwards [Ioc_mem_nhdsGT small] with b hb
  refine ⟨(slab x (x + logPrime p) 1).restrict meas, ?_, ?_, ?_⟩
  · intro z
    rw [coe_restrict, Set.indicator]
    split
    · exact le_rfl
    · exact Profile.nonneg_apply ..
  · unfold move
    rw [v.sp_slab (by simp) zero_le_one (by simp) shift]
    apply al hb.1 (j := j)
    intro z pos
    obtain ⟨hz, hle⟩ := hg z pos
    rw [coe_restrict, indicator_of_mem (by exact pos), slab, bar_mem MeasurableSet.univ _ ⟨hz, trivial⟩,
      max_eq_left zero_le_one]
    apply hb.2.trans
    exact mul_le_mul (sub_le_sub_left hle _)
      (mul_le_mul_of_nonneg_left (min_le_min (Real.exp_le_exp.mpr hz.1.le)
        (Real.exp_le_exp.mpr (yr _ pos).1.le)) wp.le)
      (by positivity) (sub_nonneg.mpr (hle.trans hc.le))
  · intro z
    contrapose!
    intro h
    rw [coe_restrict, indicator_of_notMem (by exact not_lt.mpr h)]

omit [T2Space G] [SecondCountableTopology G] [Group G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] in
private lemma inf_zero {f g : Profile G} (h : ∀ z, 0 < f z → ¬ 0 < g z) :
    f ⊓ g = 0 :=
  le_antisymm (fun _ => not_lt.mp fun hz =>
    h _ (lt_min_iff.mp hz).1 (lt_min_iff.mp hz).2) bot_le

omit [T2Space G] [SecondCountableTopology G] in
include v al hc in
theorem triple [EvalRank] {B : Box L} {f g : Profile G} {k : ℤ}
    (small : B.age ≤ 1)
    (hf : fits p 1 x c f)
    (hg : fits p d x c g)
    (hB : fits p (d ^ k) x c (B.profile (G := G)))
    (fg : ∀ z, 0 < f z → ¬ 0 < g (z * d))
    (disj : ∀ z, 0 < B.profile (z * d ^ k) → ¬(0 < f z ∨ 0 < g (z * d))) :
    (t.evG B (logPrime p)).push (l.kernel (logPrime p) (f ⊔ g)) = ⊤ := by
  rw [← zpow_zero d] at hf
  rw [← zpow_one d] at hg
  obtain ⟨b, hb, ⟨F, pF, mF, sF⟩, ⟨H, pH, mH, sH⟩, K, pK, mK, sK⟩ :=
    ((eventually_mem_nhdsWithin.and ((shadow v al hc hf).and
      ((shadow v al hc hg).and (shadow v al hc hB)))).exists)
  simp only [zpow_zero, mul_one] at sF
  rw [zpow_one] at sH
  have le := sup_le pF pH
  have meet := inf_zero (fun z zf zg => fg z (sF z zf) (sH z zg))
  refine ev_push v hb small (move_sup v hb mF mH meet le).2 mK ?_ (sup_le le pK)
  refine inf_zero fun z hz zk => disj z (sK z zk) ?_
  exact (lt_max_iff.mp hz).imp (sF z) (sH z)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
