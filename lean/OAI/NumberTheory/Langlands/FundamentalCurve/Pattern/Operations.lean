module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Sequence

/-! Arithmetic of envelopes. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set Filter Topology
open scoped NNReal

variable {X : Type*} [TopologicalSpace X]
variable {a b c d : Pattern X} {r : ℝ≥0}

@[simp] theorem single_ne_zero [T2Space X] (x : X) (r : ℝ≥0) : single x r ≠ 0 :=
  carrier_nonempty.mp ⟨x, rfl⟩

@[simp]
theorem isCutoff_zero : IsCutoff (0 : Pattern X) :=
  ⟨continuous_const, tsupport_zero⟩

@[simp]
theorem zero_envelope : (0 : Pattern X).Envelope 0 :=
  ⟨isCutoff_zero, zero_margin _⟩

@[simp]
theorem tightens_zero : (0 : Pattern X).Tightens (fun _ => 0) :=
  ⟨fun _ => zero_envelope, fun _ => zero_margin _, fun _ _ => ⟨0, zero_margin _⟩⟩

theorem IsCutoff.exists_pos (h : a.IsCutoff) (ha : a ≠ 0) : ∃ x, 0 < a x := by
  by_contra! hn
  have e : a.height = 0 := funext fun x => (hn x).antisymm (a.nonneg x)
  apply ha
  rw [← carrier_eq_empty, ← h.tsupport_eq, e, tsupport_zero]

theorem IsCutoff.add (h : a.IsCutoff) (k : b.IsCutoff) : (a + b).IsCutoff where
  continuous := h.continuous.add k.continuous
  tsupport_eq := by
    rw [carrier_add, ← h.tsupport_eq, ← k.tsupport_eq]
    unfold tsupport
    rw [← closure_union]
    congr 1
    ext x
    simp only [mem_union, Function.mem_support, add_apply, ne_eq,
      add_eq_zero_iff_of_nonneg (a.nonneg x) (b.nonneg x), not_and_or]

theorem Envelope.add (h : a.Envelope c) (k : b.Envelope d) :
    (a + b).Envelope (c + d) :=
  ⟨h.cutoff.add k.cutoff, h.margin.add k.margin⟩

theorem IsCutoff.smul (h : a.IsCutoff) (hr : 0 < r) : (r • a).IsCutoff where
  continuous := continuous_const.mul h.continuous
  tsupport_eq := by
    rw [carrier_smul, ← h.tsupport_eq]
    unfold tsupport
    congr 1
    ext
    simp [Function.mem_support, hr.ne']

theorem Envelope.smul (h : a.Envelope b) (hr : 0 < r) :
    (r • a).Envelope (r • b) :=
  ⟨h.cutoff.smul hr, h.margin.smul hr⟩

theorem margin_smul_iff :
    (r • a).Margin b ↔ a.hypo ⊆ {p | (r : ℝ) * p.2 < b p.1} :=
  ⟨fun h _ hx => (mul_le_mul_of_nonneg_left hx.2.2 r.coe_nonneg).trans_lt (h _ hx.1),
    fun h _ hx => h (mem_hypo hx)⟩

theorem Envelope.eventually_smul (h : (r • a).Envelope b) :
    ∀ᶠ t in 𝓝 r, (t • a).Envelope b := by
  let s : Set (ℝ≥0 × (X × ℝ)) := {p | (p.1 : ℝ) * p.2.2 < b p.2.1}
  have hs : IsOpen s := isOpen_lt ((NNReal.continuous_coe.comp continuous_fst).mul
    continuous_snd.snd) (h.cutoff.continuous.comp continuous_snd.fst)
  have k : {r} ×ˢ a.hypo ⊆ s := by
    rintro ⟨_, p⟩ ⟨rfl : _ = _, hp⟩
    exact margin_smul_iff.mp h.margin hp
  obtain ⟨u, v, hu, -, hr, ha, hk⟩ :=
    generalized_tube_lemma isCompact_singleton a.compact_hypo hs k
  filter_upwards [hu.mem_nhds (hr rfl)] with t ht
  exact ⟨h.cutoff, margin_smul_iff.mpr fun p hp =>
    hk (show (t, p) ∈ _ from ⟨ht, ha hp⟩)⟩

theorem Envelope.exists_gt_smul (h : (r • a).Envelope b) :
    ∃ t > r, (t • a).Envelope b :=
  ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (h.eventually_smul.filter_mono (nhdsWithin_le_nhds (s := Ioi r)))).exists

variable [LocallyCompactSpace X] [T2Space X] {F J : ℕ → Pattern X}

theorem Tightens.add (h : a.Tightens F) (k : b.Tightens J) :
    (a + b).Tightens (fun n => F n + J n) := by
  apply tightens_of_tendsto (fun n => (h.envelope n).add (k.envelope n))
    (fun n => (h.step n).add (k.step n)) _ (fun x => (h.tendsto x).add (k.tendsto x))
  intro x hx
  have ha : x ∉ a.carrier := fun hh => hx (Or.inl hh)
  have hb : x ∉ b.carrier := fun hh => hx (Or.inr hh)
  filter_upwards [h.eventually_notMem ha, k.eventually_notMem hb] with n hn kn
  exact fun hx => hx.elim hn kn

theorem Tightens.smul (h : a.Tightens F) (hr : 0 < r) :
    (r • a).Tightens (fun n => r • F n) :=
  tightens_of_tendsto (fun n => (h.envelope n).smul hr) (fun n => (h.step n).smul hr)
    (fun _ hx => h.eventually_notMem hx)
    (fun x => tendsto_const_nhds.mul (h.tendsto x))

theorem Envelope.split_add [SecondCountableTopology X] (h : (a + b).Envelope c) :
    ∃ U V, a.Envelope U ∧ b.Envelope V ∧ (U + V).Envelope c := by
  obtain ⟨F, hF⟩ := a.exists_tightens
  obtain ⟨J, hJ⟩ := b.exists_tightens
  obtain ⟨n, m⟩ := (hF.add hJ).cofinal _ h
  exact ⟨_, _, hF.envelope n, hJ.envelope n, h.cutoff, m⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
