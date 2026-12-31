module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import Mathlib.Topology.Instances.Real.Lemmas
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.Tactic.Linarith

/-!
# Separating a probe

On tensoring an object `M` with a test `t`, the quotient
`M ⊗ coker t` nearly retains full mass if the response of the test is low,
and the kernel (inside `M ⊗ t.tgt`) nearly retains full mass if the response is high.
The estimate is uniform given a bundle cover.

We deduce an additive budget lemma for two separable spectator probes on all torsion objects,
as used in fc:orb:separation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {a : R.C → ℝ} (r : IsReading a) (s : Spectator a)

namespace PointTest

variable (t : PointTest R)

include r s in
private theorem cover {X : R.C} [IsBundle X] :
    rkArrow a (X ◁ₐ t.f) = R.rk t.tgt.obj * (t.via a * a X) := by
  rw [s.rkArrow_wl r, t.rk_eq r]
  rw [(s.probe r).bundle t.tgt.obj, (s.probe r).bundle X]
  ring

variable {X M : R.C} [IsBundle X] {p : Mor X M}
include r s

theorem low_loss (hp : p.Epic) {δ : ℝ} (h : t.via a ≤ δ) :
    R.rk t.tgt.obj * (a M - δ * a X) ≤ a (M ⊗ₒ t.f.range.quot) := by
  have e := R.rightExact_left M t.f.exact_range t.f.range.proj_epic
  have add : rkArrow a (M ◁ₐ t.f) + a (M ⊗ₒ t.f.range.quot) = a (M ⊗ₒ t.tgt.obj) :=
    r.rk_add e.1 e.2
  have epi : (p ▷ₐ t.src.obj).Epic := (R.rightExact_right _).map_epic hp
  have b : rkArrow a (M ◁ₐ t.f) ≤ rkArrow a (X ◁ₐ t.f) := by
    rw [← r.rk_epic_seq epi, wr_seq_wl, ← wl_seq_wr]
    exact r.rk_seq_le_left ..
  have hi := b.trans ((cover r s t).trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (r.nonneg X)) t.pos.le))
  rw [s M t.tgt.obj] at add
  linarith only [add, hi]

theorem high_small (hp : p.Epic) {δ : ℝ} (h : 1 - δ ≤ t.via a) :
    a (M ⊗ₒ t.f.range.quot) ≤ R.rk t.tgt.obj * (δ * a X) := by
  have epi : (p ▷ₐ t.f.range.quot).Epic := (R.rightExact_right _).map_epic hp
  refine (r.epic_le epi).trans ?_
  have e := R.rightExact_left X t.f.exact_range t.f.range.proj_epic
  have add : rkArrow a (X ◁ₐ t.f) + a (X ⊗ₒ t.f.range.quot) = a (X ⊗ₒ t.tgt.obj) :=
    r.rk_add e.1 e.2
  rw [s X t.tgt.obj, cover r s] at add
  linarith only [add, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (r.nonneg X)) t.pos.le]

theorem high_loss (hp : p.Epic) {δ : ℝ} (h : 1 - δ ≤ t.via a) :
    R.rk t.tgt.obj * (a M - δ * a X) ≤ a (M ◁ₐ t.f.range.proj).ker.obj := by
  have epi : (M ◁ₐ t.f.range.proj).Epic :=
    (R.rightExact_left M).map_epic t.f.range.proj_epic
  have b := r.exact_le (Mor.exact_ker _) epi
  rw [s] at b
  linarith only [b, high_small r s t hp h]

end PointTest

/-- Can drive the first response high while driving the second low. -/
@[expose] def SeparatesReadings (a b : R.C → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : PointTest R, 1 - ε ≤ t.via a ∧ t.via b ≤ ε

open Filter Topology

variable {b l : R.C → ℝ}

include r s in
/-- If a torsion size dominates two separable spectator readings separately, it
dominates their sum. -/
theorem SeparatesReadings.budget (h : SeparatesReadings a b)
    (rb : IsReading b) (sb : Spectator b) (hl : IsTorsionSize l)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : ∀ N : R.C, ∀ [IsTorsion N], c * a N ≤ l N)
    (hb : ∀ N : R.C, ∀ [IsTorsion N], d * b N ≤ l N)
    (M : R.C) [IsTorsion M] :
    c * a M + d * b M ≤ l M := by
  obtain ⟨X,p,hX,hp⟩ := R.cover' M
  have : IsBundle X := ⟨hX⟩
  let f ε := c * (a M - ε * a X) + d * (b M - ε * b X)
  have hf : Continuous f := by unfold f; fun_prop
  suffices f 0 ≤ l M by simpa only [f, zero_mul, sub_zero] using this
  apply le_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨t,hi,lo⟩ := h ε he
  apply le_of_mul_le_mul_left _ t.pos
  rw [← hl.tensor_right]
  let g := M ◁ₐ t.f.range.proj
  have e : ShortExactA g.ker.incl g :=
    ⟨g.ker.incl_monic, g.exact_ker, (R.rightExact_left M).map_epic t.f.range.proj_epic⟩
  rw [hl.add e]
  unfold f
  rw [mul_add, mul_left_comm _ c, mul_left_comm _ d]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (t.high_loss r s hp hi) hc).trans (ha _))
    ((mul_le_mul_of_nonneg_left (t.low_loss rb sb hp lo) hd).trans (hb _))

end OAI.NumberTheory.Langlands.FundamentalCurve
