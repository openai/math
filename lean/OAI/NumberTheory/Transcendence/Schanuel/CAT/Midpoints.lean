module
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completeness and midpoint CN imply CAT comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

variable {X : Type*} [MetricSpace X]

private def good (a b : X) (t : ℝ) (c : X) : Prop :=
  t ∈ I ∧ ∀ z : X,
    dist z c ^ 2 ≤ (1-t)*dist z a^2 + t*dist z b^2 - (1-t)*t*dist a b^2

variable {a b c : X} {t : ℝ}

private theorem good.flip (hc : good a b t c) : good b a (1-t) c := by
  refine ⟨⟨sub_nonneg.mpr hc.1.2, sub_le_self 1 hc.1.1⟩, fun z => ?_⟩
  rw [dist_comm b a]
  linear_combination hc.2 z

private theorem good.dist_le (hc : good a b t c) : dist a c ≤ t*dist a b := by
  refine le_of_sq_le_sq ((hc.2 a).trans ?_) (mul_nonneg hc.1.1 dist_nonneg)
  rw [dist_self]
  exact le_of_eq (by ring)

private theorem good.dist_eq (hc : good a b t c) : dist a c = t*dist a b := by
  have h := hc.flip.dist_le
  rw [dist_comm b c, dist_comm b a] at h
  linarith [hc.dist_le, dist_triangle a c b]

private theorem good.dist_dist_le (hc : good a b t c) {s : ℝ} {d : X} (hd : good a b s d) :
    dist c d ≤ dist t s * dist a b := by
  refine le_of_sq_le_sq ((hd.2 c).trans ?_) (by positivity)
  rw [dist_comm c a, dist_comm c b, hc.dist_eq, hc.flip.dist_eq, dist_comm b a]
  rw [Real.dist_eq,mul_pow |t-s|,sq_abs]
  exact le_of_eq (by ring)

variable (mid : ∀ a b : X, ∃ m : X, ∀ z : X, dist z m ^ 2 ≤
  (dist z a ^ 2 + dist z b ^ 2)/2 - dist a b ^2 / 4)
include mid

private theorem approx (n : ℕ) (a b : X) (t : ℝ) (ht : t ∈ I) :
    ∃ s c, good a b s c ∧ |s - t| ≤ (1/2:ℝ)^n := by
  induction n generalizing a b t with
  | zero =>
    refine ⟨0,a,⟨unitInterval.zero_mem, by simp⟩, ?_⟩
    simpa [abs_of_nonneg ht.1] using ht.2
  | succ n ih =>
    wlog ht' : t ≤ 1/2 generalizing a b t
    · obtain ⟨s,c,hc,h⟩ := this b a (1-t)
        ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ (by linarith)
      refine ⟨_, _, hc.flip, ?_⟩
      rwa [show 1-s-t = -(s - (1-t)) by ring, abs_neg]
    obtain ⟨s,c,hc,h⟩ := ih a b (2*t) ⟨by linarith [ht.1], by linarith⟩
    obtain ⟨m, hm⟩ := mid a c
    refine ⟨s/2,m,⟨⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, fun z => ?_⟩, ?_⟩
    · specialize hm z
      rw [hc.dist_eq] at hm
      linear_combination hm + hc.2 z / 2
    · rw [pow_succ]
      rw [abs_le] at h ⊢
      constructor <;> linarith [h.1,h.2]

theorem of_midpoints [CompleteSpace X] : Space X where
  segment a b t := by
    choose s x hx hs using fun n => approx mid n a b t t.2
    have h : Tendsto s atTop (𝓝 (t:ℝ)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hs ?_)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hxc : CauchySeq x := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      refine squeeze_zero (fun _ => dist_nonneg) (fun p => (hx _).dist_dist_le (hx _)) ?_
      simpa using (cauchySeq_iff_tendsto_dist_atTop_0.mp h.cauchySeq).mul_const (dist a b)
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hxc
    refine ⟨p, fun z => ?_⟩
    have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
    exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hp).pow 2)
      (((h'.mul_const _).add (h.mul_const _)).sub ((h'.mul h).mul_const _))
      (fun n => (hx n).2 z)
