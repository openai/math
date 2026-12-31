module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stress
import Mathlib.Tactic.Linarith

/-!
# Abstract stress inference

Derive `Stress` from the one-step boundary inequalities and a weak chord comparison
with strict slack (only demanding the chord lower bound at full-level points).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter
open scoped Topology

variable {r : ℕ}

/-- Weak boundary and chord comparisons before continuity of the profile is known. -/
structure StressSeed (C : Cone r) (F : (Fin r → ℝ) → ℝ) : Prop where
  mono : MonotoneOn F C.dom
  chord_lt {x y z} (hx : x ∈ C.dom) (hy : y ∈ C.dom) (hz : C.Level r z)
      {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hxy : ∀ i, a * x i + b * y i < (a+b) * z i) :
      a * F x + b * F y ≤ (a+b) * F z
  step {m x} (hm : m < r) (hx : C.Level m x) {R} (hR : F x < R) :
      ∃ y, C.Level (m+1) y ∧ x ≤ y ∧ F y < R

structure StressRaw (C : Cone r) (q : ℝ) (F : (Fin r → ℝ) → ℝ) : Prop
    extends StressSeed C F where
  nonneg : 0 ≤ q
  slope (hr : 0 < r) {x} (hx : C.Level (r-1) x) :
      ∃ᶠ s in 𝓝[>] (0 : ℝ), F (fun i => x i + s) ≤ F x + q * s

variable {C : Cone r} {q : ℝ} {F : (Fin r → ℝ) → ℝ}

namespace StressSeed

variable (h : StressSeed C F)
include h

lemma full_strict {x} (hx : x ∈ C.dom) {R} (hR : F x < R) :
    ∃ z, C.Level r z ∧ (∀ i, x i < z i) ∧ F z < R := by
  obtain ⟨m, hx⟩ := hx
  have aux : ∀ n, m ≤ n → n ≤ r → ∃ y, C.Level n y ∧ x ≤ y ∧ F y < R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => ⟨x, hx, le_rfl, hR⟩
    | succ n _ ih =>
      intro hn
      obtain ⟨y, hy, hxy, hyR⟩ := ih (by omega)
      obtain ⟨z, hz, hyz, hzR⟩ := h.step hn hy hyR
      exact ⟨z, hz, hxy.trans hyz, hzR⟩
  obtain ⟨y, hy, hxy, hyR⟩ := aux _ hx.num le_rfl
  let z (s : ℝ) i := (1+s) * y i
  have tz : Tendsto z (𝓝[>] 0) (𝓝 y) := by
    have : Continuous z := continuous_pi fun _ =>
      (continuous_const.add continuous_id).mul continuous_const
    have hz0 : z 0 = y := by ext; simp [z]
    rw [← hz0]; exact this.continuousWithinAt
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), F y + 2*s*(F y-F 0) < R :=
    (show Continuous (fun s => F y + 2*s*(F y-F 0)) from by fun_prop)
      |>.continuousWithinAt |>.tendsto |>.eventually (gt_mem_nhds (by simpa))
  obtain ⟨s, hz, hR', hs⟩ := ((tz.eventually hy.eventually_full).and
    (ev.and self_mem_nhdsWithin)).exists
  change 0 < s at hs
  refine ⟨z s, hz, fun i => (hxy i).trans_lt ?_, ?_⟩
  · simpa using mul_lt_mul_of_pos_right (show (1:ℝ) < 1+s by linarith)
      (hy.pos i.isLt)
  have hxy' (i) : 1 * z s i + 2*s * 0 < (1 + 2*s) * y i := by
    dsimp [z]; linarith [mul_pos hs (hy.pos i.isLt)]
  have hch := h.chord_lt hz.mem C.origin.mem hy one_pos
    (mul_pos (by norm_num) hs) hxy'
  linarith

lemma chord {x y z} (hx : x ∈ C.dom) (hy : y ∈ C.dom) (hz : z ∈ C.dom)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxy : ∀ i, a * x i + b * y i ≤ (a+b) * z i) :
    a * F x + b * F y ≤ (a+b) * F z := by
  by_contra! hbad
  obtain ⟨w, hw, hzw, hw'⟩ := h.full_strict hz ((lt_div_iff₀' (add_pos ha hb)).mpr hbad)
  exact ((lt_div_iff₀' (add_pos ha hb)).mp hw').not_ge
    (h.chord_lt hx hy hw ha hb fun i => (hxy i).trans_lt
      (mul_lt_mul_of_pos_left (hzw i) (add_pos ha hb)))

end StressSeed

namespace StressRaw

variable (h : StressRaw C q F)
include h

lemma diagonal (hr : 0 < r) {x y} (hx : C.Level (r-1) x) (hy : y ∈ C.dom)
    {d : ℝ} (hd : 0 < d) (hxy : ∀ i, y i ≤ x i + d) :
    F y ≤ F x + q * d := by
  obtain ⟨s, hFs, hz, hs, hsd⟩ := ((h.slope hr hx).and_eventually <|
    (hx.step_base hr).and <| (eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd))).exists
  change 0 < s at hs
  have hc := h.chord hx.mem hy hz.mem (sub_pos.mpr hsd) hs fun i => by
    linarith [mul_le_mul_of_nonneg_left (hxy i) hs.le]
  exact le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_left hFs hd.le]) hs

lemma bound {x y} (hx : x ∈ C.dom) (hy : y ∈ C.dom) (δ : ℝ)
    (hδ : 0 ≤ δ) (hxy : ∀ i, y i ≤ x i + δ) :
    F y ≤ F x + q * δ := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simpa using h.mono hy hx (fun i => by simpa using hxy i)
  rcases r.eq_zero_or_pos with rfl | hr
  · exact (h.mono hy hx (fun i => Fin.elim0 i)).trans
      (le_add_of_nonneg_right (mul_nonneg h.nonneg hδ.le))
  by_contra! hbad
  obtain ⟨z, hz, hxz, hFz⟩ := h.full_strict hx ((lt_sub_iff_add_lt).mpr hbad)
  obtain ⟨w, d, hw, hd, hzw⟩ := hz.to_base hr
  have hu := h.diagonal hr hw hz.mem hd (fun i => (hzw i).le)
  have hc := h.chord hw.mem hy hz.mem hδ hd fun i => by
    have := (hxy i).trans (add_le_add_left (hxz i).le δ)
    rw [hzw] at this ⊢
    linarith [mul_le_mul_of_nonneg_left this hd.le]
  linarith [mul_le_mul_of_nonneg_left hu hδ.le, mul_lt_mul_of_pos_left hFz hd]

theorem stress : Stress C q F where
  nonneg := h.nonneg
  bound := h.bound
  concave := by
    refine concaveOn_iff_forall_pos.mpr ⟨C.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    simpa only [hab, one_mul, smul_eq_mul] using
      h.chord hx hy (C.convex hx hy ha.le hb.le hab) ha hb
        (fun i => by rw [hab, one_mul]; exact le_rfl)

end StressRaw
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
