module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under

/-!
# The compact hypograph

Used to construct and control envelopes in Lemma `fc:gates:envelope`.
We use `X × ℝ` rather than `X × ℝ≥0`; the latter is a closed subspace.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-- Truncated hypograph of a pattern. -/
def hypo (a : Pattern X) : Set (X × ℝ) :=
  {p | p.1 ∈ a.carrier ∧ p.2 ∈ Icc 0 (a p.1)}

theorem bdd (a : Pattern X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, a x ≤ C := by
  obtain ⟨C, h⟩ := (a.upper.upperSemicontinuousOn _).bddAbove_of_isCompact a.isCompact
  refine ⟨max 0 C, le_max_left .., fun x => ?_⟩
  by_cases hx : x ∈ a.carrier
  · exact (h ⟨x, hx, rfl⟩).trans (le_max_right ..)
  · rw [of_notMem hx]; exact le_max_left ..

theorem compact_hypo (a : Pattern X) : IsCompact a.hypo := by
  obtain ⟨C, _, h⟩ := a.bdd
  have e : a.hypo =
      a.carrier ×ˢ Icc 0 C ∩ {p | p.2 ≤ a p.1} := by
    ext x
    exact ⟨fun ⟨hx, h₀, h₁⟩ => ⟨⟨hx, h₀, h₁.trans (h _)⟩, h₁⟩,
        fun ⟨⟨hx, h₀, _⟩, h₁⟩ => ⟨hx, h₀, h₁⟩⟩
  rw [e]
  exact (a.isCompact.prod isCompact_Icc).inter_right
    (upperSemicontinuous_iff_IsClosed_hypograph.mp a.upper)

variable {a b : Pattern X} {Q : (X → ℝ) → Prop}

theorem hypo_mono (h : a ≤ b) : a.hypo ⊆ b.hypo :=
  fun _ hx => ⟨h.1 hx.1, hx.2.1, hx.2.2.trans (h.2 _)⟩

theorem mem_hypo {x : X} (hx : x ∈ a.carrier) : (x, a x) ∈ a.hypo :=
  ⟨hx, a.nonneg x, le_rfl⟩

theorem margin_iff_hypo : a.Margin b ↔ a.hypo ⊆ {p | p.2 < b p.1} :=
  ⟨fun h _ hp => hp.2.2.trans_lt (h _ hp.1), fun h _ hx => h (mem_hypo hx)⟩

theorem Envelope.mem_nhdsSet (h : a.Envelope b) : {p | p.2 < b p.1} ∈ 𝓝ˢ a.hypo :=
  (isOpen_lt continuous_snd (h.cutoff.continuous.comp continuous_fst)).mem_nhdsSet.mpr
    (margin_iff_hypo.mp h.margin)

/-- Approximate the truncated hypograph from outside. -/
theorem CanBlend.exists_envelope_hypo (B : CanBlend Q)
    {s : Set (X × ℝ)} (hs : s ∈ 𝓝ˢ a.hypo) :
    ∃ F, a.Envelope F ∧ Q F.height ∧ F.hypo ⊆ s := by
  obtain ⟨u, hus, hu, ha⟩ := mem_nhdsSet.mp hs
  let P (x : X) (r : ℝ) := ∀ t ∈ Icc 0 r, (x, t) ∈ u
  suffices h : ∀ x ∈ a.carrier, ∃ t, a x < t ∧ ∀ᶠ y in 𝓝 x, P y t by
    obtain ⟨F, hF, qF, pF⟩ := B.exists_envelope_under a P
      (fun _ _ _ _ h k t ht => k t ⟨ht.1, ht.2.trans h⟩) h
    exact ⟨F, hF, qF, fun _ hx => hus (pF _ hx.1 _ hx.2)⟩
  intro x hx
  have fib : ({x} : Set X) ×ˢ Icc 0 (a x) ⊆ u := by
    rintro ⟨_, t⟩ ⟨rfl : _ = _, ht⟩
    exact ha ⟨hx, ht⟩
  obtain ⟨v, w, hv, hw, xv, ww, hvw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hu fib
  obtain ⟨r0, r, hr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hw.mem_nhds (ww ⟨a.nonneg x, le_rfl⟩))
  obtain ⟨z, hz, zr⟩ := exists_between hr.2
  refine ⟨z, hz, mem_of_superset (hv.mem_nhds (xv rfl)) ?_⟩
  intro y yv t ht
  refine hvw ⟨yv, ?_⟩
  rcases le_or_gt t (a x) with h|h
  · exact ww ⟨ht.1, h⟩
  · exact hsub ⟨hr.1.trans h, ht.2.trans_lt zr⟩

theorem CanBlend.exists_between (B : CanBlend Q) (h : a.Envelope b) :
    ∃ F, a.Envelope F ∧ Q F.height ∧ F.Envelope b := by
  obtain ⟨F, hF, qF, k⟩ := B.exists_envelope_hypo h.mem_nhdsSet
  exact ⟨F, hF, qF, h.cutoff, margin_iff_hypo.mpr k⟩

variable [LocallyCompactSpace X] [T2Space X]

theorem exists_envelope_hypo {s : Set (X × ℝ)} (hs : s ∈ 𝓝ˢ a.hypo) :
    ∃ F, a.Envelope F ∧ F.hypo ⊆ s := by
  simpa using canBlend_true.exists_envelope_hypo hs

theorem exists_envelope_carrier {s : Set X} (hs : s ∈ 𝓝ˢ a.carrier) :
    ∃ F, a.Envelope F ∧ F.carrier ⊆ s := by
  have hn : Prod.fst ⁻¹' s ∈ 𝓝ˢ a.hypo :=
    mem_nhdsSet_iff_forall.mpr fun _ hx =>
      continuous_fst.continuousAt (mem_nhdsSet_iff_forall.mp hs _ hx.1)
  obtain ⟨F, hF, k⟩ := exists_envelope_hypo hn
  exact ⟨F, hF, fun _ hx => k (mem_hypo hx)⟩

theorem Envelope.exists_between (h : a.Envelope b) : ∃ F, a.Envelope F ∧ F.Envelope b := by
  simpa using canBlend_true.exists_between h

theorem Envelope.inter {c : Pattern X} (h : a.Envelope b) (g : a.Envelope c) :
    ∃ F, a.Envelope F ∧ F.Envelope b ∧ F.Envelope c := by
  obtain ⟨F, hF, k⟩ := exists_envelope_hypo (inter_mem h.mem_nhdsSet g.mem_nhdsSet)
  exact ⟨F, hF,
    ⟨h.cutoff, margin_iff_hypo.mpr (k.trans inter_subset_left)⟩,
    g.cutoff, margin_iff_hypo.mpr (k.trans inter_subset_right)⟩

theorem le_of_forall_envelope (h : ∀ F, b.Envelope F → a ≤ F) : a ≤ b := by
  have k : a.hypo ⊆ b.hypo := by
    intro x hx
    by_contra hb
    obtain ⟨F, hF, k⟩ := exists_envelope_hypo (compl_singleton_mem_nhdsSet_iff.mpr hb)
    exact k (hypo_mono (h F hF) hx) rfl
  refine ⟨fun _ hx => (k (mem_hypo hx)).1, fun x => ?_⟩
  by_cases hx : x ∈ a.carrier
  · exact (k (mem_hypo hx)).2.2
  · rw [of_notMem hx]; exact b.nonneg x

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
