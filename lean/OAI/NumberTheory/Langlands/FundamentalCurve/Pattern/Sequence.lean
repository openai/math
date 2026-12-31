module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Hypo
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Tightening sequences

Existence and properties from Lemma `fc:gates:envelope`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

section Existence

variable [SecondCountableTopology X] {Q : (X → ℝ) → Prop}

private theorem basis (a : Pattern X) :
    ∃ S : ℕ → Set (X × ℝ), (∀ n, S n ∈ 𝓝ˢ a.hypo) ∧
      ∀ U ∈ 𝓝ˢ a.hypo, ∃ n, S n ⊆ U := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨r, -, hr, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h := Metric.hasBasis_nhdsSet_thickening a.compact_hypo
  refine ⟨fun n => Metric.thickening (r n) a.hypo, fun n => h.mem_of_mem (hr n), ?_⟩
  intro U hU
  obtain ⟨δ, hδ, δU⟩ := h.mem_iff.mp hU
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨n, (Metric.thickening_mono hn.le _).trans δU⟩

theorem CanBlend.exists_tightens (B : CanBlend Q) (a : Pattern X) :
    ∃ F, a.Tightens F ∧ ∀ n, Q (F n).height := by
  obtain ⟨S, hS, basis⟩ := basis a
  let P (n : ℕ) := {F : Pattern X // a.Envelope F ∧ Q F.height ∧ F.hypo ⊆ S n}
  have step (n : ℕ) (f : P n) : ∃ g : P (n + 1), g.val.Margin f.val := by
    obtain ⟨g, e, q, k⟩ := B.exists_envelope_hypo
      (inter_mem (hS (n + 1)) f.property.1.mem_nhdsSet)
    exact ⟨⟨g, e, q, k.trans inter_subset_left⟩, margin_iff_hypo.mpr (k.trans inter_subset_right)⟩
  choose next spec using step
  obtain ⟨f0, p0⟩ := B.exists_envelope_hypo (hS 0)
  let f : ∀ n, P n := Nat.rec ⟨f0, p0⟩ next
  refine ⟨fun n => (f n).val, ⟨fun n => (f n).property.1, fun n => spec n (f n), ?_⟩,
    fun n => (f n).property.2.1⟩
  intro U e
  obtain ⟨n, k⟩ := basis _ e.mem_nhdsSet
  exact ⟨n, margin_iff_hypo.mpr ((f n).property.2.2.trans k)⟩

theorem exists_tightens (a : Pattern X) : ∃ F, a.Tightens F := by
  simpa using canBlend_true.exists_tightens a

end Existence

namespace Tightens

variable {a b : Pattern X} {F J : ℕ → Pattern X}

theorem eventually_hypo (h : a.Tightens F) {s} (hs : s ∈ 𝓝ˢ a.hypo) :
    ∀ᶠ n in atTop, (F n).hypo ⊆ s := by
  obtain ⟨U, e, k⟩ := exists_envelope_hypo hs
  exact (h.eventually_margin e).mono fun _ m => (hypo_mono m.le).trans k

/-- Binary product version of persistence. Any finite product follows
similarly (compactness, or iterating the generalized tube lemma). -/
theorem eventually_prod (h : a.Tightens F) (k : b.Tightens J)
    {s} (hs : s ∈ 𝓝ˢ (a.hypo ×ˢ b.hypo)) :
    ∀ᶠ n in atTop, (F n).hypo ×ˢ (J n).hypo ⊆ s := by
  rw [a.compact_hypo.nhdsSet_prod_eq b.compact_hypo] at hs
  obtain ⟨u, hu, v, hv, hsub⟩ := mem_prod_iff.mp hs
  filter_upwards [h.eventually_hypo hu, k.eventually_hypo hv] with n h k
    using (prod_mono h k).trans hsub

theorem iInter_hypo (h : a.Tightens F) :
    (⋂ n, (F n).hypo) = a.hypo := by
  refine Subset.antisymm ?_ (subset_iInter fun n => hypo_mono (h.envelope n).le)
  intro x hx
  by_contra ha
  obtain ⟨n, k⟩ := (h.eventually_hypo (compl_singleton_mem_nhdsSet_iff.mpr ha)).exists
  exact k (mem_iInter.mp hx n) rfl

theorem eventually_carrier (h : a.Tightens F) {s} (hs : s ∈ 𝓝ˢ a.carrier) :
    ∀ᶠ n in atTop, (F n).carrier ⊆ s := by
  obtain ⟨U, e, k⟩ := exists_envelope_carrier hs
  exact (h.eventually_margin e).mono fun _ m => m.le.1.trans k

theorem eventually_notMem (h : a.Tightens F) {x} (hx : x ∉ a.carrier) :
    ∀ᶠ n in atTop, x ∉ (F n).carrier :=
  (h.eventually_carrier (compl_singleton_mem_nhdsSet_iff.mpr hx)).mono
    (fun _ k hv => k hv rfl)

theorem iInter_carrier (h : a.Tightens F) :
    (⋂ n, (F n).carrier) = a.carrier := by
  refine Subset.antisymm ?_ (subset_iInter fun n => (h.envelope n).le.1)
  intro x hx
  by_contra ha
  obtain ⟨n, k⟩ := (h.eventually_notMem ha).exists
  exact k (mem_iInter.mp hx n)

theorem tendsto (h : a.Tightens F) (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (a x)) := by
  refine tendsto_order.2 ⟨fun _ h₀ => Eventually.of_forall fun n =>
    h₀.trans_le ((h.envelope n).le.2 x), ?_⟩
  intro t ht
  have ha : (x, t) ∉ a.hypo := fun hx => ht.not_ge hx.2.2
  filter_upwards [h.eventually_hypo (compl_singleton_mem_nhdsSet_iff.mpr ha)] with n k
  have h₀ := (a.nonneg x).trans_lt ht
  by_contra! h
  exact k ⟨mem_carrier (h₀.trans_le h), h₀.le, h⟩ rfl

end Tightens

variable {F : ℕ → Pattern X}

omit [LocallyCompactSpace X] in
theorem exists_margin (h : Antitone F) {U : Pattern X} (hu : Continuous U.height)
    (point : ∀ x, ∃ n, x ∈ (F n).carrier → F n x < U x) :
    ∃ n, (F n).Margin U := by
  by_contra! never
  let s n := (F n).carrier ∩ {x | U x ≤ F n x}
  have k n : IsCompact (s n) :=
    (F n).isCompact.inter_right
      ((upperSemicontinuous_iff_IsClosed_hypograph.mp (F n).upper).preimage
        (continuous_id.prodMk hu))
  have dec n : s (n + 1) ⊆ s n := by
    have le := h (Nat.le_succ n)
    exact fun x hx => ⟨le.1 hx.1, hx.2.trans (le.2 x)⟩
  have ne n : (s n).Nonempty := by
    by_contra h
    exact never n (fun x hx => lt_of_not_ge (fun le => h ⟨x, hx, le⟩))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s dec ne (k 0) (fun n => (k n).isClosed)
  obtain ⟨n, hn⟩ := point x
  have hs := mem_iInter.mp hx n
  exact (hn hs.1).not_ge hs.2

omit [LocallyCompactSpace X] in
theorem tightens_of_tendsto {a : Pattern X}
    (e : ∀ n, a.Envelope (F n))
    (step : ∀ n, (F (n + 1)).Margin (F n))
    (out : ∀ x, x ∉ a.carrier → ∀ᶠ n in atTop, x ∉ (F n).carrier)
    (lim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (a x))) :
    a.Tightens F where
  envelope := e
  step := step
  cofinal U h := by
    have anti : Antitone F := antitone_nat_of_succ_le fun n => (step n).le
    apply exists_margin anti h.cutoff.continuous
    intro x
    by_cases hx : x ∈ a.carrier
    · obtain ⟨n, hn⟩ := ((lim x).eventually (gt_mem_nhds (h.margin x hx))).exists
      exact ⟨n, fun _ => hn⟩
    · obtain ⟨n, hn⟩ := (out x hx).exists
      exact ⟨n, fun k => (hn k).elim⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
