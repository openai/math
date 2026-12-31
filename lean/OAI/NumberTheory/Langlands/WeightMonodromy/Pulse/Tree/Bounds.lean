module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Plan
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Tactic

/-!
# Pulse tree numeric domain

Collect the common scale inequalities (`Node.Deck`).
In particular they feed `waterfall`, whose method and usage are
explained in `../Waterfall/Tactic.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree

open NumberField MT Chain
open Real hiding Angle

variable {W : Web} {K : GField} {p : Plan W K}

abbrev Plan.z (p : Plan W K) := 4*p.v

def Sky (W : Web) : Prop :=
  A^4 ≤ r W ∧ (r W)^100 ≤ W.R

lemma Ample.sky (h : Ample W.R) : Sky W :=
  ⟨h.big, h.jump⟩

lemma root_ge_one (K : GField) : 1 ≤ rootDiscr K := by
  rw [rootDiscr_def]
  apply Real.one_le_rpow _ (by positivity)
  have h : 1 ≤ |discr K| := by have := abs_pos.mpr (discr_ne_zero K); omega
  exact_mod_cast h

lemma Plan.OK.v (h : p.OK) : r W ≤ p.v := by
  unfold Plan.v V
  linarith only [log_nonneg (root_ge_one K), log_nonneg h.pieces]

lemma Plan.OK.rd (h : p.OK) :
    log (rootDiscr K) ∈ Set.Icc 0 p.v := by
  have hr : 0 ≤ r W := by waterfall [h.ample.sky]
  refine ⟨log_nonneg (root_ge_one K), ?_⟩
  unfold Plan.v V
  linarith only [hr, log_nonneg h.pieces]

namespace Node

variable (t : Node p)

def X := W.R^20000 * (t.k:ℝ)^2 * p.M^2

abbrev farm : Farm W K where
  S := p.S
  J := t.J
  k := t.k
  H := t.H
  X := t.X
  U := t.X^20000
  u := 10^6 * log t.X

def Body (lb : ℝ) : Prop :=
  (t.k:ℝ) = t.root^2 ∧
  1 ≤ p.M ∧ lb ≤ t.X ∧
  p.v ∈ Set.Icc (r W) W.R ∧
  log (rootDiscr K) ∈ Set.Icc 0 p.v ∧
  W.L ∈ Set.Icc 1 (r W) ∧
  1 ≤ K.d ∧ 0 < W.c ∧ 0 < t.u ∧
  p.D ∈ Set.Icc 1 (W.R^2) ∧
  p.T ∈ Set.Icc 0 (A*p.v) ∧
  p.N ∈ Set.Icc 0 ((r W)^7) ∧
  t.H ∈ Set.Icc
    ((1/4 - t.gap)*W.R*t.k*t.u/W.c)
    (4*W.R*t.k*t.u/W.c) ∧
  W.δ ∈ Set.Icc
    (1/(W.R^10000*t.H))
    ((1+t.gap)/(W.R^10000*t.H)) ∧
  t.J.cost ∈ Set.Icc 0 (K.d*t.u) ∧
  t.J.mass ∈ Set.Icc 0 (K.d:ℝ) ∧
  log t.k ∈ Set.Icc 0 (2*t.root) ∧
  log t.X ∈ Set.Icc 0 (30000*p.v + 2*log t.k) ∧
  log t.farm.U = 20000 * log t.X

def Deck : Prop :=
  Sky W ∧
  W.R^64 ≤ t.root ∧
  t.Body (W.R^20000 * (t.k:ℝ)^2 * p.M^2)

lemma k_eq : (t.k:ℝ) = t.root^2 :=
  (Real.sq_sqrt (Nat.cast_nonneg _)).symm

namespace Valid

variable {t} (h : t.Valid)
include h

lemma root_le : W.R^64 ≤ t.root := by
  apply Real.le_sqrt_of_sq_le
  waterfall [h.ok.ample.sky, h.order]

lemma body {lb} (bound : lb ≤ t.X) : t.Body lb := by
  refine ⟨t.k_eq, h.ok.pieces, bound, ⟨h.ok.v, h.ok.cap⟩, h.ok.rd,
    h.ok.L, K.d_pos, h.ok.c, exp_pos _, h.ok.basic, h.ok.extra, h.ok.surcharge,
    h.temp, h.delta,
    ⟨t.J.cost_nonneg, h.clip.cost⟩, ⟨t.J.mass_nonneg, h.clip.mass⟩, ?_, ?_, ?_⟩
  · rw [t.k_eq, Real.log_pow]
    have big : 1 ≤ t.root := by waterfall [h.ok.ample.sky, h.root_le]
    waterfall [big, log_nonneg big, log_le_self (zero_le_one.trans big)]
  · have hR : 0 < W.R := by waterfall [h.ok.ample.sky]
    have hk : 1 ≤ (t.k:ℝ) := by waterfall [h.ok.ample.sky, h.order]
    have hM := h.ok.pieces
    have hv : log p.M ≤ p.v := by
      unfold Plan.v V
      linarith only [h.ok.rd.1, (show 0 ≤ log W.R by waterfall [h.ok.ample.sky])]
    rw [X, Real.log_mul, Real.log_mul, Real.log_pow, Real.log_pow, Real.log_pow]
    · waterfall [h.ok.ample.sky, h.ok.v, log_nonneg hM, hv, log_nonneg hk]
    all_goals positivity
  · rw [farm, Real.log_pow]
    norm_num

lemma deck : t.Deck :=
  ⟨h.ok.ample.sky, h.root_le, h.body le_rfl⟩

lemma temp_pos : 0 < t.H := by waterfall [h.deck]

lemma x_pos : 0 < t.X := by waterfall [h.deck]

lemma prec :
    (t.prec:ℝ) ∈ Set.Icc (t.k*p.rate/W.L) (t.k*p.rate/W.L + 1) :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by waterfall [h.deck])).le⟩

lemma reps (n : ℕ) :
    Reps K W.p n (n*W.L+p.z) := by
  apply (h.ok.ample.reps ..).weaken
  waterfall [h.deck] unfold [Web.L]

lemma digit : Reps K W.p 1 p.z := by
  apply (h.ok.ample.reps ..).weaken
  waterfall [h.deck] unfold [Web.L]

lemma large : Large t.X := by waterfall [h.deck]

lemma openFarm : t.farm.Open := by
  refine ⟨h.ok.armed.toReady, h.ok.source, h.clip.narrow _, ?_, h.large, ⟨h.temp_pos, ?_, ?_⟩, ?_, ?_⟩
  · waterfall [h.deck]
  · waterfall [h.deck]
  · waterfall [h.deck]
  · exact ⟨by waterfall [h.deck], h.ok.ample.area.trans (by waterfall [h.deck])⟩
  · apply (log_le_iff_le_exp (pow_pos h.x_pos _)).mp
    rw [log_pow]
    waterfall [h.deck]

lemma leaf (hk : (t.k:ℝ) ≤ W.R^256) :
    t.Deck ∧ t.root ≤ W.R^128 ∧ log t.k ≤ 256 * r W := by
  have kpos : 0 < (t.k:ℝ) := by waterfall [h.deck]
  refine ⟨h.deck, (Real.sqrt_le_iff).mpr ⟨by waterfall [h.deck], ?_⟩, ?_⟩
  · apply hk.trans; waterfall []
  · have hlog := Real.log_le_log kpos hk
    rwa [Real.log_pow] at hlog

end Valid
end Node
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree
