module

public import OAI.NumberTheory.Langlands.Jordan
public import Mathlib.MeasureTheory.Measure.Regular
import OAI.NumberTheory.Langlands.MaskBounds
import OAI.NumberTheory.Langlands.Jordan.Subdivision
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Bracketing moving plaques
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter Topology Set MeasureTheory

variable {I H : Type} [TopologicalSpace H] [MeasurableSpace H] {μ : Measure H} {u : Filter I}

/-- A plaque moving within a chart, asymptotic to the indicated plaque. -/
structure Follows (u : Filter I) (s : Jordan μ) (t : I → Jordan μ) : Prop where
  inner (k : Set H) : IsCompact k → k ⊆ interior (↑s : Set H) →
    ∀ᶠ i in u, k ⊆ (↑(t i) : Set H)
  outer (v : Set H) : IsOpen v → closure (↑s : Set H) ⊆ v →
    ∀ᶠ i in u, (↑(t i) : Set H) ⊆ v

lemma Follows.const (s : Jordan μ) : Follows u s (fun _ => s) where
  inner _ _ hk := Eventually.of_forall fun _ => hk.trans interior_subset
  outer _ _ hv := Eventually.of_forall fun _ => subset_closure.trans hv

variable {s : Jordan μ} {t : I → Jordan μ}

section Group
variable [Group H] [IsTopologicalGroup H]

omit [MeasurableSpace H] in
private lemma slide {k v : Set H} (hk : IsCompact k)
    (hv : IsOpen v) (h : k ⊆ v) {g : I → H} (hg : Tendsto g u (𝓝 1)) :
    ∀ᶠ i in u, ∀ x ∈ k, g i * x ∈ v := by
  apply Plaque.eventually_compact _ _ hk
  intro x hx
  have c := (hg.comp (show Tendsto Prod.fst (u ×ˢ 𝓝 x) _ from tendsto_fst)).mul tendsto_snd
  obtain ⟨a,ha,b,hb,sub⟩ := mem_prod_iff.mp
    (c (hv.mem_nhds (by simpa using h hx)))
  exact ⟨b,hb, Eventually.mono ha fun i hi y hy => sub (a := (i,y)) ⟨hi,hy⟩⟩

lemma Follows.translate {g : I → H} (hg : Tendsto g u (𝓝 1))
    (h : ∀ᶠ i in u, ∀ x, x ∈ s ↔ g i * x ∈ t i) :
    Follows u s t where
  inner _ hk hk' := by
    filter_upwards [h, slide hk isOpen_interior hk' (by simpa using hg.inv :
      Tendsto (fun i => (g i)⁻¹) u (𝓝 1))] with i hi hi' x hx
    simpa using (hi _).mp (interior_subset (hi' x hx))
  outer _ hv hv' := by
    filter_upwards [h, slide s.isJordan.compact hv hv' hg] with i hi hi' x hx
    have hs : (g i)⁻¹ * x ∈ s := (hi _).mpr (by simpa)
    simpa using hi' _ (subset_closure hs)

end Group

variable [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [T2Space H] [μ.Regular]

lemma Follows.smaller (h : Follows u s t) {V : Set ℝ} (hV : V ∈ 𝓝 (μ.real s)) :
    ∃ a ≤ s, (∀ᶠ i in u, a ≤ t i) ∧ μ.real a ∈ V := by
  obtain ⟨ε, pos, hv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  have eq := measure_interior_of_null_frontier s.isJordan.null
  obtain ⟨k,hs,hk,hk'⟩ := Plaque.inner (μ := μ) isOpen_interior.measurableSet (eq.trans_ne s.finite) pos
  rw [Measure.real, eq, ← Measure.real] at hk'
  obtain ⟨a,_,hka,ha⟩ := Jordan.exists_between μ hk isOpen_interior hs
  have le : a ≤ s := subset_closure.trans (ha.trans interior_subset)
  refine ⟨a, le, (h.inner _ a.isJordan.compact ha).mono (fun _ h => subset_closure.trans h), hv ?_⟩
  have lo := measureReal_mono hka a.finite
  have hi := measureReal_mono (show (↑a : Set H) ⊆ s from le) s.finite
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith

lemma Follows.bigger (h : Follows u s t) {V : Set ℝ} (hV : V ∈ 𝓝 (μ.real s))
    {k : Set H} (hk : IsOpen k) (hsk : closure (↑s : Set H) ⊆ k) :
    ∃ a ≥ s, (∀ᶠ i in u, t i ≤ a) ∧ μ.real a ∈ V ∧ (↑a : Set H) ⊆ k := by
  obtain ⟨ε, pos, hv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  have eq := measure_closure_of_null_frontier s.isJordan.null
  obtain ⟨B, hb, op, fin, near⟩ := Plaque.outer (eq.trans_ne s.finite) pos
  rw [show μ.real (closure (↑s : Set H)) = μ.real s from congrArg ENNReal.toReal eq] at near
  obtain ⟨a, oa, sa, ha⟩ := Jordan.exists_between μ s.isJordan.compact (hk.inter op)
    (subset_inter hsk hb)
  refine ⟨a,subset_closure.trans sa,h.outer _ oa sa,hv ?_,
    subset_closure.trans (ha.trans inter_subset_left)⟩
  have hi := measureReal_mono (subset_closure.trans (ha.trans inter_subset_right)) fin
  have lo := measureReal_mono (subset_closure.trans sa) a.finite
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
