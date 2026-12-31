module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Theorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Fee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.RigReady
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.FeeAdd
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Efficiency
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.RadMask
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP

/-!
# Exact fees on stable families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G]

open Filter Topology

omit h in
private lemma squeeze_exp {a b : ℝ}
    (k : ∀ d : ℝ, 0 < d → a ≤ Real.exp d * b ∧ b ≤ Real.exp d * a) : a = b := by
  have t (x : ℝ) : Tendsto (fun d => Real.exp d * x) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      ((Real.continuous_exp.tendsto 0).mul_const x))
  exact le_antisymm
    (ge_of_tendsto (t _) (eventually_mem_nhdsWithin.mono fun d hd => (k d hd).1))
    (ge_of_tendsto (t _) (eventually_mem_nhdsWithin.mono fun d hd => (k d hd).2))

variable [HaveTapeDepth] {p : Nat.Primes} {u w : ℝ}
    (hp : p ∈ r.motion.retained) (le : u ≤ w)
include hp le

local notation "F" => fun B => Ladder.fee (r.ladder B) p u w
local notation "m" => fun B U => (w-u) * r.M B w U

lemma fee_eq {U} (x : r.Stable B U) (v : (r.S B w).Visible (U w)) :
    (r.ladder B).fee p u w (U w) = (w-u) * r.M B w (U w) := by
  refine squeeze_exp fun d hd => Fuse.bisect (p := fun B => ∀ U,
    r.Stable B U → (r.S B w).Visible (U w) →
    F B (U w) ≤ Real.exp d * m B (U w) ∧ m B (U w) ≤ Real.exp d * F B (U w))
    hd ?_ ?_ B U x v
  · intro B small V y vis
    obtain ⟨lo, hi⟩ := h.bounds (y.splits w)
    have s := h.sound B
    have live : (r.ladder B).Live V := s.live (fun _ _ _ => y.rad) vis
    obtain ⟨a, b⟩ := s.bounds hp le live
    have narrow : B.band.upper ≤ Real.exp d * B.band.lower := by
      unfold FBand.upper FBand.lower
      rw [← Real.exp_add, Real.exp_le_exp]
      exact sub_le_iff_le_add.mp small.le
    have z := sub_nonneg.mpr le
    have t := (Real.exp_pos d).le
    have c := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right narrow (rk_nonneg (V w))) z
    constructor
    · refine b.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo z) t))
      linarith only [c]
    · refine (mul_le_mul_of_nonneg_left hi z).trans (le_trans ?_ (mul_le_mul_of_nonneg_left a t))
      linarith only [c]
  · intro B C D g l r' V y vis
    obtain ⟨a,b⟩ := l _ (h.restrict_stable g.left y) (vis.push _ _)
    obtain ⟨a',b'⟩ := r' _ (h.restrict_stable g.right y) (vis.push _ _)
    dsimp only
    rw [h.fee_add g hp le (y.splits w) vis, h.M_add g (y.splits w),
      mul_add, mul_add, mul_add]
    exact ⟨add_le_add a a', add_le_add b b'⟩

lemma fees (B) : ∃ i, r.Fees B p u w i := by
  have s := h.sound B
  exact ⟨fun A => (r.ladder B).fee p u w ((r.radial B p u w).push A), {
    continuous := (s.continuous_fee hp u w).comp (Mor.continuous_push _)
    increment := by
      intro A x
      have y := x.push (r.S B w) (r.rad B p u w)
      refine ⟨y, (s.fee_receipt hp le y).trans ?_⟩
      rw [(s.iso hp le).monic.pull_push]
    stable := by
      intro U x v
      rw [x.rad hp le, h.fee_eq hp le x ((s.live (fun _ _ _ => x.rad) v).vis w), M, M,
        h.dial_eq x w u]
  }⟩

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
