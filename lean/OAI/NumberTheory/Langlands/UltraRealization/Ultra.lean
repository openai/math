module

public import OAI.NumberTheory.Langlands.Concave.Close
public import OAI.NumberTheory.Langlands.UltraRealization.Recovery
public import OAI.NumberTheory.Langlands.UltraLimit
import OAI.NumberTheory.Langlands.UltraRealization.RecoveryMetric
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Relaxation along ultra-realizations

`R.ultra o g c`: relaxed objective on X from stage objectives g in
the ultra-realization R, after subtracting centering constants c.
`R.ultraPair` for pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UltraRealization

open Filter
open scoped Topology

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
variable {R : UltraRealization U X Y} {x y : X} {u : ∀ i, Y i}

section

variable (R)

/-- Scaled and centered value. -/
def value (g : ∀ i, Concave (Y i)) (c : ι → ℝ) (i : ι) (y : Y i) : ℝ :=
  R.scale i ^ 2 * g i y - c i

/-- Strictly earned points (for relaxation). -/
def earns (g : ∀ i, Concave (Y i)) (c : ι → ℝ) : Set (X × ℝ) :=
  {p | ∃ u, R.Realizes u p.1 ∧ ∀ᶠ i in U.f, u i ∈ (g i).dom ∧ p.2 ≤ R.value g c i (u i)}

/-- Relaxed objective. -/
def ultra (o : X) (g : ∀ i, Concave (Y i)) (c : ι → ℝ) : Concave X :=
  Concave.closeAt o (R.earns g c)

def ultraPair (o : X) (E : ∀ i, DegreePair (Y i)) (ch cv : ι → ℝ) : DegreePair X where
  h := R.ultra o (fun i => (E i).h) ch
  v := R.ultra o (fun i => (E i).v) cv
  nonempty := ⟨o, Concave.closeAt_mem .., Concave.closeAt_mem ..⟩

/-- A witness with uniform lower and linear upper bounds. -/
def Controls (g : ∀ i, Concave (Y i)) (c : ι → ℝ) (w : ∀ i, Y i) : Prop :=
  ∃ A B C : ℝ, ∀ᶠ i in U.f, w i ∈ (g i).dom ∧ C ≤ R.value g c i (w i) ∧
    ∀ y ∈ (g i).dom, R.value g c i y ≤ A * (R.scale i * dist y (w i)) + B

def Tame (o : X) (g : ∀ i, Concave (Y i)) (c : ι → ℝ) : Prop :=
  ∃ w, R.Realizes w o ∧ R.Controls g c w

def TamePair (o : X) (E : ∀ i, DegreePair (Y i)) (ch cv : ι → ℝ) : Prop :=
  ∃ w, R.Realizes w o ∧ R.Controls (fun i => (E i).h) ch w ∧ R.Controls (fun i => (E i).v) cv w

/-- The realization gives the full ultralimit. -/
def Full : Prop :=
  ∀ (u : ∀ i, Y i) (x : X) (C : ℝ), (∀ᶠ i in U.f, R.scale i * dist (u i) (R.rep x i) ≤ C) →
    ∃ y, R.Realizes u y

end

variable {o : X} {g : ∀ i, Concave (Y i)} {c : ι → ℝ}
variable {E : ∀ i, DegreePair (Y i)} {ch cv : ι → ℝ}

lemma ultra_mem : o ∈ (R.ultra o g c).dom := Concave.closeAt_mem ..

lemma ultraPair_mem : o ∈ (R.ultraPair o E ch cv).dom := ⟨ultra_mem, ultra_mem⟩

lemma value_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ι) (y : Y i) :
    R.value (fun i => (E i).mix a b) (fun i => a * ch i + b * cv i) i y =
      a * R.value (fun i => (E i).h) ch i y + b * R.value (fun i => (E i).v) cv i y := by
  unfold value
  rw [DegreePair.mix_apply _ ha hb]
  ring

lemma TamePair.h (H : R.TamePair o E ch cv) : R.Tame o (fun i => (E i).h) ch :=
  let ⟨w, hw, hw', _⟩ := H
  ⟨w, hw, hw'⟩

lemma TamePair.v (H : R.TamePair o E ch cv) : R.Tame o (fun i => (E i).v) cv :=
  let ⟨w, hw, _, hw'⟩ := H
  ⟨w, hw, hw'⟩

lemma TamePair.mix (H : R.TamePair o E ch cv) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    R.Tame o (fun i => (E i).mix a b) (fun i => a * ch i + b * cv i) := by
  obtain ⟨w, hw, ⟨A, B, C, h⟩, A', B', C', v⟩ := H
  refine ⟨w, hw, a * A + b * A', a * B + b * B', a * C + b * C', ?_⟩
  filter_upwards [h, v] with i hi vi
  simp only [value_mix ha hb]
  refine ⟨⟨hi.1, vi.1⟩, add_le_add (by gcongr; exact hi.2.1) (by gcongr; exact vi.2.1), ?_⟩

  intro y hy
  exact (add_le_add (mul_le_mul_of_nonneg_left (hi.2.2 _ hy.1) ha.le)
    (mul_le_mul_of_nonneg_left (vi.2.2 _ hy.2) hb.le)).trans_eq (by ring)

lemma Tame.canClose [CAT0 X] [∀ i, CAT0 (Y i)]
    (h : R.Tame o g c) : Concave.CanClose o (R.earns g c) := by
  obtain ⟨w, hw, A, B, C, h⟩ := h
  refine ⟨⟨C, Concave.subset_relax ⟨w, hw, h.mono fun i hi => ⟨hi.1, hi.2.1⟩⟩⟩,
    ⟨A, B, ?_⟩, ?_⟩
  · rintro x r ⟨u, hu, he⟩
    refine ge_of_tendsto (((hu.tendsto_dist hw).const_mul A).add_const B) ?_
    filter_upwards [he, h] with i ei hi using ei.2.trans (hi.2.2 _ ei.1)
  rintro x r y s ⟨u, hu, he⟩ ⟨v, hv, he'⟩ t ht ht'
  refine Concave.subset_relax ⟨_, hu.interp hv ht ht', ?_⟩
  filter_upwards [he, he'] with i ui vi
  dsimp at *
  refine ⟨(g i).concave.1 ui.1 vi.1 ht ht', ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left ui.2 (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left vi.2 ht)).trans ?_
  unfold value
  linarith [mul_le_mul_of_nonneg_left ((g i).concave.2 ui.1 vi.1 ht ht') (sq_nonneg (R.scale i))]

open scoped NNReal

section

variable (U) (s : ι → ℝ≥0) (o₀ : ∀ i, Y i) (hs : ∀ i, 0 < s i)

/-- Canonical realization by the full ultra-limit. -/
def canonical (hs : ∀ i, 0 < s i) :
    UltraRealization U (UltraLimit U.ultra s o₀) Y where
  scale i := s i
  rep := UltraLimit.rep
  pos := hs
  tendsto_dist x y := x.represents_rep.tendsto_dist y.represents_rep

variable {U s o₀}

lemma canonical_realizes {x : UltraLimit U.ultra s o₀} :
    (canonical U s o₀ hs).Realizes u x ↔ UltraLimit.Represents u x :=
  x.represents_rep.represents_iff.symm

lemma canonical_full : (canonical U s o₀ hs).Full := by
  intro u x C h
  exact ⟨_, (canonical_realizes hs).mpr
    (UltraLimit.represents_mk u (x.represents_rep.bound.trans ⟨C, h⟩))⟩

end

lemma controls_of_slope {C : ℝ} {s : ι → ℝ} {a : ℝ}
    (ha : Tendsto (fun i => R.value g c i (u i)) U.f (𝓝 a))
    (h : ∀ᶠ i in U.f, (g i).SlopeLe (u i) (s i) ∧ R.scale i * s i ≤ C) :
    R.Controls g c u := by
  obtain ⟨b, hb⟩ := exists_lt a
  obtain ⟨d, hd⟩ := exists_gt a
  refine ⟨C, d, b, ?_⟩
  filter_upwards [ha.eventually (Icc_mem_nhds hb hd), h] with i ia hi
  refine ⟨hi.1.mem, ia.1, fun y hy => ?_⟩
  rw [dist_comm]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hi.2
    (mul_nonneg (R.pos i).le dist_nonneg)) ia.2)
  unfold value
  linarith [mul_le_mul_of_nonneg_left (hi.1.le hy) (sq_nonneg (R.scale i))]

lemma controls_of_ceiling {B : ℝ}
    (h : ∀ᶠ i in U.f, u i ∈ (g i).dom ∧ -B ≤ R.value g c i (u i) ∧
      ∀ y ∈ (g i).dom, R.value g c i y ≤ B) :
    R.Controls g c u :=
  ⟨0, B, -B, by simpa only [zero_mul, zero_add]⟩

end OAI.NumberTheory.Langlands.UltraRealization
