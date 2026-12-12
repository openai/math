module

public import OAI.NumberTheory.Vojta.Unbounded.Four.MinimalExceptionStatement
public import OAI.NumberTheory.Vojta.Unbounded.Four.TripleBound
public import OAI.NumberTheory.Vojta.Unbounded.Four.Necessity.ExcessStatement
public import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimateStatement
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import OAI.NumberTheory.Vojta.Unbounded.Four.SurfaceLocus
import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.ExceptionalEquations

/-!
# Conclusion of C

Apply the two function-field (arithmetic) results to our plane
curves to get `Criterion`; hence the minimal exception by starting
from an exception of bounded degree. Deduce C using correctness of
the geometric test and the algorithm.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter

attribute [local instance] functionFieldTheory

variable {c : ℝ}

private lemma box_iff (s : Curve) :
    Box c s ↔ s.g ≤ 1 ∧ c * (2 * (s.g : ℝ) - 2 + s.r) ≤ s.m := by
  have e : -(2 : ℝ) + s.r = s.r - 2 := by ring
  cases h : s.g with
  | zero => simp [Box, h, e]
  | succ n => cases n <;> simp [Box, h]

private lemma r_bound (s : Curve) : s.r ≤ 4 * s.m := by
  have h := marks_ncard_le s.f
  rw [s.deg_lineDiv, Nat.card_fin] at h
  unfold Curve.r
  exact_mod_cast h

private lemma criterion (up : Sufficiency) (dn : Necessity) (hc : 1 < c) :
    Criterion c where
  good s hs u hu := by
    rw [box_iff, not_and_or, not_le, not_le] at hs
    obtain ⟨C, hC⟩ := up s.Fn s.f (Curve.f_ne_zero s) (Curve.f_generate s) c
      (one_pos.trans hc) (by rw [Curve.deg_lineDiv, Int.cast_natCast]; exact hs) u hu
    refine ⟨C, fun E _ x _ hx hmem => ?_⟩
    obtain ⟨P, hP⟩ := Curve.exists_lift s hx
    rw [← hP] at hmem ⊢
    exact hC P E hmem
  forced s hs := by
    rw [box_iff] at hs
    obtain ⟨E, hE, h⟩ := dn s.Fn s.f (Curve.f_ne_zero s)
      (by rw [Curve.deg_lineDiv]; exact_mod_cast Curve.m_pos s)
      c hc hs.1 (by rw [Curve.deg_lineDiv, Int.cast_natCast]; exact hs.2)
    refine ⟨E, hE, fun M p hn => ?_⟩
    have hp : ∀ᶠ P : Place s.Fn in cofinite, ¬ MvPolynomial.eval (P.res ∘ s.χ) p = 0 := by
      rw [← not_frequently, Curve.frequently_res_iff]
      obtain ⟨x, hx, hx'⟩ := hn
      exact fun hd => hx' (locus_subset_of_dvd hd hx)
    obtain ⟨P, ⟨hmem, hlt⟩, hne, hx, he⟩ :=
      ((h M).and_eventually (hp.and (Curve.eventually_res s))).exists
    refine ⟨_, ⟨hx, fun h => hne h.2⟩, ?_⟩
    rw [← he]
    exact ⟨hmem, hlt⟩

/-- Computable degree bound for every curve in the box. -/
@[expose] public def DegreeBound (D : ℕ → ℕ) : Prop :=
  Computable D ∧ ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 1 + 1 / n ≤ c →
    ∀ p ∈ bad c, p.totalDegree ≤ D n

public theorem minimalException_of_curveBounds (up : Sufficiency) (dn : Necessity) {D : ℕ → ℕ} (hi : Initial D)
    (test : ∀ (s : Curve) (g r : ℕ), LowGenus.test g s.m r s.poly ↔ g ≤ 1 ∧ s.g = g ∧ s.r = r) :
    OAI.NumberTheory.Vojta.Unbounded.MinimalFourTermException ∧ DegreeBound D := by
  obtain ⟨hD, e⟩ := hi
  have sm (c : ℝ) (hc : 1 < c) : Smallest c := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
    obtain ⟨p, hp, _, h⟩ := e (n + 1) (by omega) c
      (by push_cast; exact (lt_sub_iff_add_lt'.mp hn).le)
    exact (criterion up dn hc).smallest (one_pos.trans hc).le hp h
  have hb : DegreeBound D := by
    refine ⟨hD, fun n hn c hc q hq => ?_⟩
    obtain ⟨p, hp, hd, h⟩ := e n hn c hc
    have hc' : 1 < c := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hc
    exact ((criterion up dn hc').bound hp h hq).trans hd
  refine ⟨⟨sm, algorithm bad ?_ (fun c hc => (sm c hc).finite)
    (fun c hc => (sm c hc).rational) ⟨D, hb⟩⟩, hb⟩
  intro c _ p
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hg, hle⟩ := (box_iff _).mp hs
    exact ⟨s.valid, _, _, hg, r_bound s, (test s ..).mpr ⟨hg, rfl, rfl⟩, hle⟩
  · rintro ⟨hp, g, r, _, _, ht, hle⟩
    let s : Curve := ⟨p, hp⟩
    obtain ⟨hg, rfl, rfl⟩ := (test s g r).mp ht
    exact ⟨s, (box_iff _).mpr ⟨hg, hle⟩, rfl⟩

end OAI.NumberTheory.Vojta.Unbounded.Four
