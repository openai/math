module

public import OAI.NumberTheory.Langlands.Length.EGap
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extended gap completeness implies closure under directed joins with bounded length

More generally a monotone directed family with bounded extended diameter has a limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Length

open scoped Ac ENNReal Topology
open Filter

variable {C : Ac} [Abel C] (ℓ : Length C ℝ≥0∞) {X : C} {ι : Type*}

/-- Local instance only: the subobject space has a different default (metric)
structure for real length. -/
@[instance_reducible]
def sbPseudoEMetricSpace (X : C) : PseudoEMetricSpace (Sb X) where
  edist := ℓ.sbEDist
  edist_self := ℓ.sbEDist_self
  edist_comm := ℓ.sbEDist_comm
  edist_triangle := ℓ.sbEDist_triangle

@[instance_reducible]
def Faithful.sbEMetricSpace {ℓ : Length C ℝ≥0∞} (h : ℓ.Faithful) (X : C) :
    EMetricSpace (Sb X) where
  toPseudoEMetricSpace := ℓ.sbPseudoEMetricSpace X
  eq_of_edist_eq_zero := h.sbEDist_eq_zero.mp

/-- Convergence of subobjects in extended distance. -/
def TendstoSb (s : ι → Sb X) (l : Filter ι) (S : Sb X) : Prop :=
  Tendsto (fun i => ℓ.sbEDist (s i) S) l (𝓝 0)

theorem tendstoSb_iff (s : ι → Sb X) (l : Filter ι) (S : Sb X) :
    letI := ℓ.sbPseudoEMetricSpace X
    ℓ.TendstoSb s l S ↔ Tendsto s l (𝓝 S) := by
  let := ℓ.sbPseudoEMetricSpace X
  exact (tendsto_iff_edist_tendsto_0 (f := s)).symm

theorem tendstoSb_const (S : Sb X) (l : Filter ι) :
    ℓ.TendstoSb (fun _ => S) l S := by
  simp [TendstoSb, tendsto_const_nhds]

theorem eGap_le_add (S T S' T' : Sb X) :
    ℓ.eGap S T ≤ ℓ.eGap S' T' + (ℓ.sbEDist S S' + ℓ.sbEDist T T') := by
  calc
    _ ≤ _ := ℓ.eGap_triangle S S' T
    _ ≤ _ := add_le_add (ℓ.eGap_le_sbEDist ..) (ℓ.eGap_triangle S' T' T)
    _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (ℓ.eGap_le_sbEDist ..))
    _ = _ := by rw [sbEDist_comm _ T, add_left_comm]

variable {ℓ}

namespace TendstoSb

variable {s t : ι → Sb X} {l : Filter ι} {S T : Sb X}

theorem eGap (hs : ℓ.TendstoSb s l S) (ht : ℓ.TendstoSb t l T) :
    Tendsto (fun i => ℓ.eGap (s i) (t i)) l (𝓝 (ℓ.eGap S T)) := by
  unfold TendstoSb at *
  have h := hs.add ht
  rw [add_zero] at h
  have hc : Tendsto (fun _ : ι => ℓ.eGap S T) l (𝓝 (ℓ.eGap S T)) := tendsto_const_nhds
  have hr := hc.add h
  rw [add_zero] at hr
  have hl := ENNReal.Tendsto.sub hc h (.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun i => ?_)
    (fun i => ℓ.eGap_le_add ..)
  rw [tsub_le_iff_right, sbEDist_comm _ _ S, sbEDist_comm _ _ T]
  exact ℓ.eGap_le_add ..

theorem sb (hs : ℓ.TendstoSb s l S) :
    Tendsto (fun i => ℓ.sb (s i)) l (𝓝 (ℓ.sb S)) := by
  simpa using hs.eGap (ℓ.tendstoSb_const ⊥ l)

theorem le_of_eventually [l.NeBot] (hs : ℓ.TendstoSb s l S) (ht : ℓ.TendstoSb t l T)
    (hf : ℓ.Faithful) (hle : ∀ᶠ i in l, s i ≤ t i) : S ≤ T := by
  apply hf.eGap_eq_zero.mp
  exact tendsto_nhds_unique (hs.eGap ht) (tendsto_const_nhds.congr'
    (hle.mono fun i hi => (ℓ.eGap_of_le hi).symm))

theorem unique [l.NeBot] (hs : ℓ.TendstoSb s l S) (ht : ℓ.TendstoSb s l T)
    (hf : ℓ.Faithful) : S = T :=
  le_antisymm (hs.le_of_eventually ht hf (Eventually.of_forall fun _ => le_rfl))
    (ht.le_of_eventually hs hf (Eventually.of_forall fun _ => le_rfl))

variable [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

theorem isLUB (hs : ℓ.TendstoSb s atTop S) (hf : ℓ.Faithful) (h : Monotone s) :
    IsLUB (Set.range s) S := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (ℓ.tendstoSb_const _ _).le_of_eventually hs hf
      ((eventually_ge_atTop i).mono fun _ hi => h hi)
  · intro T hT
    exact hs.le_of_eventually (ℓ.tendstoSb_const _ _) hf
      (Eventually.of_forall fun i => hT (Set.mem_range_self _))

theorem isGLB (hs : ℓ.TendstoSb s atTop S) (hf : ℓ.Faithful) (h : Antitone s) :
    IsGLB (Set.range s) S := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact hs.le_of_eventually (ℓ.tendstoSb_const _ _) hf
      ((eventually_ge_atTop i).mono fun _ hi => h hi)
  · intro T hT
    exact (ℓ.tendstoSb_const _ _).le_of_eventually hs hf
      (Eventually.of_forall fun i => hT (Set.mem_range_self _))

end TendstoSb

namespace EComplete

theorem completeSpace (hc : ℓ.EComplete) (X : C) :
    letI := ℓ.sbPseudoEMetricSpace X
    CompleteSpace (Sb X) := by
  let := ℓ.sbPseudoEMetricSpace X
  refine EMetric.complete_of_cauchySeq_tendsto fun s hs => ?_
  obtain ⟨S, hS⟩ := hc X s (EMetric.cauchySeq_iff.mp hs)
  exact ⟨S, EMetric.tendsto_atTop.mpr hS⟩

variable [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

private theorem cauchy_chain {A : Type*} [PseudoEMetricSpace A] (s : ι → A)
    (chain : ∀ ⦃i j k⦄, i ≤ j → j ≤ k →
      edist (s k) (s j) + edist (s j) (s i) = edist (s k) (s i))
    {r : ℝ≥0∞} (hr : r < ⊤) (h : ∀ ⦃i j⦄, i ≤ j → edist (s j) (s i) ≤ r) :
    CauchySeq s := by
  let P := {a : ι × ι // a.1 ≤ a.2}
  let d (a : P) := edist (s a.val.2) (s a.val.1)
  let i : ι := Classical.ofNonempty
  have : Nonempty P := ⟨⟨(i, i), le_rfl⟩⟩
  have hlt : (⨆ a, d a) < ⊤ := (iSup_le fun a => h a.property).trans_lt hr
  refine uniformity_basis_edist.cauchy_iff.mpr ⟨?_, fun ε hε => ?_⟩
  · exact inferInstance
  have h' := ENNReal.lt_add_right hlt.ne (ENNReal.half_pos hε.ne').ne'
  rw [add_comm, ENNReal.add_iSup] at h'
  obtain ⟨⟨⟨i', j⟩, hij⟩, hpair⟩ := lt_iSup_iff.mp h'
  refine ⟨{x | edist x (s j) < ε / 2}, ?_, ?_⟩
  · change ∀ᶠ k in atTop, edist (s k) (s j) < ε / 2
    filter_upwards [eventually_ge_atTop j] with k hk
    apply lt_of_add_lt_add_right (a := edist (s j) (s i'))
    rw [chain hij hk]
    exact (le_iSup d ⟨(i', k), hij.trans hk⟩).trans_lt hpair
  · intro x hx y hy
    change edist x y < ε
    exact (edist_triangle_right x y (s j)).trans_lt
      ((ENNReal.add_lt_add hx hy).trans_eq (ENNReal.add_halves ε))

theorem tendsto_chain (hc : ℓ.EComplete) (s : ι → Sb X)
    (chain : ∀ ⦃i j k⦄, i ≤ j → j ≤ k →
      ℓ.sbEDist (s k) (s j) + ℓ.sbEDist (s j) (s i) = ℓ.sbEDist (s k) (s i))
    {r : ℝ≥0∞} (hr : r < ⊤) (h : ∀ ⦃i j⦄, i ≤ j → ℓ.sbEDist (s j) (s i) ≤ r) :
    ∃ S, ℓ.TendstoSb s atTop S := by
  let := ℓ.sbPseudoEMetricSpace X
  have : CompleteSpace (Sb X) := hc.completeSpace X
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete (cauchy_chain s chain hr h)
  exact ⟨S, (ℓ.tendstoSb_iff ..).mpr hS⟩

variable {s : ι → Sb X}

theorem tendsto_monotone (hc : ℓ.EComplete) (hm : Monotone s)
    {r : ℝ≥0∞} (hr : r < ⊤) (h : ∀ ⦃i j⦄, i ≤ j → ℓ.eGap (s j) (s i) ≤ r) :
    ∃ S, ℓ.TendstoSb s atTop S := by
  refine hc.tendsto_chain s (fun i j k hij hjk => ?_) hr (fun i j hij => ?_)
  · rw [ℓ.sbEDist_of_le (hm hjk), ℓ.sbEDist_of_le (hm hij),
      ℓ.sbEDist_of_le (hm (hij.trans hjk))]
    exact ℓ.eGap_chain (hm hjk) (hm hij)
  · rw [ℓ.sbEDist_of_le (hm hij)]
    exact h hij

theorem tendsto_antitone (hc : ℓ.EComplete) (hm : Antitone s)
    {r : ℝ≥0∞} (hr : r < ⊤) (h : ∀ ⦃i j⦄, i ≤ j → ℓ.eGap (s i) (s j) ≤ r) :
    ∃ S, ℓ.TendstoSb s atTop S := by
  refine hc.tendsto_chain s (fun i j k hij hjk => ?_) hr (fun i j hij => ?_)
  · rw [add_comm, sbEDist_comm _ _ (s i), ℓ.sbEDist_of_le (hm hij),
      sbEDist_comm _ _ (s j), ℓ.sbEDist_of_le (hm hjk),
      sbEDist_comm _ _ (s i), ℓ.sbEDist_of_le (hm (hij.trans hjk))]
    exact ℓ.eGap_chain (hm hij) (hm hjk)
  · rw [sbEDist_comm, ℓ.sbEDist_of_le (hm hij)]
    exact h hij

/-- A directed set of subobjects of bounded length has a supremum with limiting length. -/
theorem isLUB_directed (hc : ℓ.EComplete) (hf : ℓ.Faithful)
    (A : Set (Sb X)) (hd : DirectedOn (· ≤ ·) A)
    {r : ℝ≥0∞} (hr : r < ⊤) (h : ∀ S ∈ A, ℓ.sb S ≤ r) :
    ∃ S, IsLUB A S ∧ ℓ.sb S = ⨆ T ∈ A, ℓ.sb T := by
  rcases Set.eq_empty_or_nonempty A with rfl | ha
  · exact ⟨⊥, ⟨fun _ hp => hp.elim, fun _ _ => bot_le⟩, by simp⟩
  have := ha.coe_sort
  have : IsDirectedOrder A := ⟨hd.directed_val⟩
  have hm : Monotone (Subtype.val : A → Sb X) := fun _ _ h => h
  have hb {i j : A} (_ : i ≤ j) : ℓ.eGap j.val i.val ≤ r := by
    apply le_trans _ (h _ j.property)
    rw [← eGap_bot]
    exact ℓ.eGap_anti_right _ bot_le
  obtain ⟨S, hS⟩ := hc.tendsto_monotone hm hr @hb
  refine ⟨S, by simpa using hS.isLUB hf hm, ?_⟩
  have := tendsto_nhds_unique hS.sb (tendsto_atTop_iSup (ℓ.sb_mono.comp hm))
  simpa only [iSup_subtype] using this

end EComplete

end OAI.NumberTheory.Langlands.Length
