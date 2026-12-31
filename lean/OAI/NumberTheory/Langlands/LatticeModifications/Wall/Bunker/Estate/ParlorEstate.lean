module

public import Mathlib.Analysis.Normed.Module.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows

/-!
# Surplus templates in one estate

Fixing a stage with an interior grade `H(w, a)`, one may enlarge
any weak grade to an interior grade with strict surplus by
adding a small multiple of the interior one. This still has the
form `H(z, b)`. Its gross cost is close to the old one,
and determined by the orchard gross at `z`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate

open LinearAlgebra.Langlands

open Filter Topology AG

variable {R : Roster} {S : Shape R}
  {B : Bunker S} {σ : Type} [Fintype σ] (E : B.Estate σ)

/-- Surplus for small perturbations in the width. -/
lemma eventually_surplus {i : B.I} {P : B.Line i} {x d}
    (h : P - E.H i x d ∈ (B.M i).special.gd.positive) :
    ∀ᶠ x' in 𝓝 x, P - E.H i x' d ∈ (B.M i).special.gd.weak := by
  have p : Pattern (fun x => P - E.H i x d) :=
    (Pattern.const _).sub (((Pattern.pi continuous_id').map _).sub (Pattern.const _))
  exact (p.eventually h).mono fun _ h => PointedCone.mem_of_mem_algInterior h

/-- One interior grade dominates a bounded family. -/
lemma big_grade {i : B.I} {P : B.Line i}
    (h : P ∈ (B.M i).special.gd.positive) (d : B.Fee i) (X : ℝ) :
    ∃ G ∈ (B.M i).special.gd.positive, ∀ x, ‖x‖ ≤ X →
      G - E.H i x d ∈ (B.M i).special.gd.weak := by
  have p : Pattern (fun t : (σ → ℝ) × ℝ => P - E.H i t.1 (t.2 • d)) :=
    (Pattern.const _).sub (((Pattern.pi continuous_fst).map _).sub
      (((Pattern.const _).smul continuous_snd).map _))
  have hp : P - E.H i 0 ((0 : ℝ) • d) ∈ (B.M i).special.gd.positive := by
    simpa [H] using h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (p.eventually (x := 0) hp)
  obtain ⟨c, hc, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c * max X 1 < r :=
    (exists_between (show 0 < r / max X 1 by positivity)).imp fun _ hc =>
      ⟨hc.1, (lt_div_iff₀ (by positivity)).mp hc.2⟩
  refine ⟨c⁻¹ • P, (B.M i).special.gd.positive.smul_mem (inv_pos.mpr hc) h, ?_⟩
  intro x hx
  have hb : c • (x, (1 : ℝ)) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le,
      Prod.norm_def, norm_one]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (max_le_max_right _ hx) hc.le) hcr
  have hs : P - c • E.H i x d ∈ (B.M i).special.gd.weak := by
    rw [← H_smul]
    have hb' : (c • x, c) ∈ Metric.ball 0 r := by simpa using hb
    change ∀ {z : (σ → ℝ) × ℝ}, z ∈ Metric.ball 0 r →
      P - E.H i z.1 (z.2 • d) ∈ (B.M i).special.gd.positive at hball
    have hp' := hball hb'
    dsimp only at hp'
    exact PointedCone.mem_of_mem_algInterior hp'
  simpa [smul_sub, inv_smul_smul₀ hc.ne'] using
    (B.M i).special.gd.weak.smul_mem (inv_nonneg.mpr hc.le) hs

variable {E} {D : B.Ledger}

/-- Interior grade dominating two bills, when one covers the other
at scale `m`. The resulting `z h` have small gross cost. -/
lemma Sound.paired_surplus
    (s : E.Sound) (p : D.Paid) {w} (hw : E.wide w)
    {x y f g} {m : ℝ} (hy : E.weak y g) (hm : 0 < m)
    (hx : E.weak (m • y - x) (m • g - f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i d e z h, E.H i z h ∈ (B.M i).special.gd.positive ∧
      B.fee i d = f ∧ B.fee i e = g ∧
      m • E.H i z h - E.H i x d ∈ (B.M i).special.gd.positive ∧
      E.H i z h - E.H i y e ∈ (B.M i).special.gd.positive ∧
      (E.orchard D).gross z ≤ (E.orchard D).gross y + ε := by
  have := s.neBot
  obtain ⟨i, ⟨a, ha⟩, ⟨hg, hy⟩, ⟨hf, hx⟩⟩ :=
    ((s.eventually_access hw).and ((s.eventually_weak hy).and (s.eventually_weak hx))).exists
  let e := B.rep i g
  let d := m • e - B.rep i (m • g - f)
  have hd : B.fee i d = f := by
    rw [show d = m • e - B.rep i (m • g - f) from rfl, map_sub, map_smul, show B.fee i e = g from hg,
      show B.fee i _ = _ from hf, sub_sub_cancel]
  have hx' : m • E.H i y e - E.H i x d ∈ (B.M i).special.gd.weak := by
    rw [← H_smul, ← H_sub, show m • e - d = _ from sub_sub_cancel _ _]
    exact hx
  have cont : Continuous (E.orchard D).gross := by
    simp_rw [show (E.orchard D).gross = _ from funext (s.gross p i)]
    exact (p.honest i).continuous_gross ((Pattern.pi continuous_id').map _)
  have hlim : Tendsto (fun t : ℝ => (E.orchard D).gross (t • w + y)) (𝓝[>] 0)
      (𝓝 ((E.orchard D).gross y)) := by
    apply cont.continuousAt.tendsto.comp
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ))
      (((show Tendsto id (𝓝 (0 : ℝ)) _ from tendsto_id).smul_const w).add_const y))
  obtain ⟨t, ht, hcost⟩ := (eventually_mem_nhdsWithin.and
    (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  change 0 < t at ht
  refine ⟨i, d, e, t • w + y, t • a + e, ?_, hd, hg, ?_, ?_, le_of_lt hcost⟩
  · rw [H_add, H_smul]
    exact PointedCone.add_mem_algInterior
      ((B.M i).special.gd.positive.smul_mem ht ha) hy
  · rw [H_add, H_smul, smul_add, add_sub_assoc]
    exact PointedCone.add_mem_algInterior
      ((B.M i).special.gd.positive.smul_mem hm
        ((B.M i).special.gd.positive.smul_mem ht ha)) hx'
  · rw [H_add, H_smul, add_sub_cancel_right]
    exact (B.M i).special.gd.positive.smul_mem ht ha

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate
