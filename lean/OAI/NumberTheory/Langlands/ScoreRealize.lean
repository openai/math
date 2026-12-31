module

public import OAI.NumberTheory.Langlands.Score.Score
public import OAI.NumberTheory.Langlands.GridCountable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Realizing scores on grids

Measurable isotone functions on a grid represent scores. This representation modulo ae
equality preserves the lattice operations, score order and continuous monotone functional
calculus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set Filter

variable {Ω Θ : Type*}
  [Preorder Ω] [MeasurableSpace Ω] [Preorder Θ] [MeasurableSpace Θ]
  {L : Type*} [CompleteLattice L] [Ranked L]

theorem UpperEvent.Ici (t : ℝ) : UpperEvent (Ici t) :=
  ⟨measurableSet_Ici, isUpperSet_Ici _⟩

theorem UpperEvent.Ioi (t : ℝ) : UpperEvent (Ioi t) :=
  ⟨measurableSet_Ioi, isUpperSet_Ioi _⟩

theorem UpperEvent.ge {f : Ω → ℝ} (hf : Measurable f) (hm : Monotone f) (t : ℝ) :
    UpperEvent {ω | t ≤ f ω} :=
  (Ici t).preimage hf hm

namespace Grid

variable (G : Grid Ω L)

/-- A function represents a score. -/
structure Realizes (F : Score L) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  mono : Monotone f
  cut_ge (t : ℝ) : G.cut {ω | t ≤ f ω} = F.ge t

variable [CutOK L]

theorem cut_preimage (f : Ω → ℝ) (hf : Measurable f) (hm : Monotone f)
    {a : Set ℝ} (ha : UpperEvent a) :
    G.cut (f ⁻¹' a) = ⨆ t ∈ a, G.cut {ω | t ≤ f ω} := by
  refine le_antisymm ?_ (iSup₂_le fun _ ht => G.cut_mono (.ge hf hm _) (ha.preimage hf hm)
    (fun _ h => ha.upper h ht))
  by_cases h : ∃ t ∈ a, ∀ u ∈ a, t ≤ u
  · obtain ⟨t, ht, ht'⟩ := h
    exact le_iSup₂_of_le t ht (G.cut_mono (ha.preimage hf hm) (.ge hf hm _) (fun _ => ht' _))
  push Not at h
  have e : f ⁻¹' a = ⋃ t : {t : ℚ // (t : ℝ) ∈ a}, {ω | (t.val : ℝ) ≤ f ω} := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hw
      obtain ⟨t, ht, htw⟩ := h _ hw
      obtain ⟨q, htq, hqw⟩ := exists_rat_btwn htw
      exact ⟨⟨q, ha.upper htq.le ht⟩, hqw.le⟩
    · rintro ⟨q, hq⟩
      exact ha.upper hq q.prop
  rw [e, G.cut_iUnion (fun _ => .ge hf hm _)]
  exact iSup_le fun t => le_iSup₂_of_le (t.val : ℝ) t.prop le_rfl

/-- Build a score on a grid. -/
def score (f : Ω → ℝ) (hf : Measurable f) (hm : Monotone f) : Score L where
  ge t := G.cut {ω | t ≤ f ω}
  ge_eq t := by
    refine le_antisymm (le_iInf₂ fun s hs =>
      G.cut_mono (.ge hf hm _) (.ge hf hm _) (fun _ => hs.le.trans)) ?_
    have e : {ω | t ≤ f ω} = ⋂ q : {q : ℚ // (q : ℝ) < t}, {ω | (q.val : ℝ) ≤ f ω} := by
      ext ω
      rw [mem_iInter, mem_ofPred]
      refine ⟨fun h q => q.prop.le.trans h, fun h => ?_⟩
      by_contra! hw
      obtain ⟨q, hwq, hqt⟩ := exists_rat_btwn hw
      exact hwq.not_ge (h ⟨q, hqt⟩)
    rw [e, G.cut_iInter (fun _ => .ge hf hm _)]
    exact le_iInf fun q => iInf₂_le_of_le (q.val : ℝ) q.prop le_rfl
  iSup_ge_eq_top := by
    simpa using (G.cut_preimage f hf hm .univ).symm
  iInf_ge_eq_bot := by
    have e : (⋂ q : ℚ, {ω | (q : ℝ) ≤ f ω}) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred, notMem_empty, iff_false, not_forall, not_le]
      exact exists_rat_gt _
    apply bot_unique
    rw [← G.cut_empty, ← e, G.cut_iInter (fun _ => .ge hf hm _)]
    exact (le_iInf fun _ => iInf_le _ _)

@[simp] theorem ge_score (f : Ω → ℝ) (hf hm) (t : ℝ) :
    (G.score f hf hm).ge t = G.cut {ω | t ≤ f ω} := rfl

theorem realizes_score (f : Ω → ℝ) (hf hm) : G.Realizes (G.score f hf hm) f :=
  ⟨hf, hm, fun _ => rfl⟩

theorem realizes_constant (c : ℝ) : G.Realizes (.constant c) (fun _ => c) := by
  refine ⟨measurable_const, monotone_const, fun t => ?_⟩
  by_cases h : t ≤ c <;> simp [h]

theorem realizes_zero : G.Realizes 0 (fun _ => 0) := G.realizes_constant 0

theorem realizes_ind {s} (hs : UpperEvent s) :
    G.Realizes (.ind (G.cut s)) (s.indicator (fun _ => 1)) := by
  refine ⟨measurable_const.indicator hs.meas, ?_, fun t => ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ s
    · simp [hx, hs.upper hxy hx]
    · by_cases hy : y ∈ s <;> simp [hx, hy]
  · have e : {ω | t ≤ s.indicator (fun _ => 1) ω} =
        if t ≤ 0 then univ else if t ≤ 1 then s else ∅ := by
      ext ω
      by_cases h : t ≤ 0
      · by_cases hw : ω ∈ s <;> simp [h, hw, h.trans zero_le_one]
      · by_cases hw : ω ∈ s <;> by_cases ht : t ≤ 1 <;> simp [h, hw, ht]
    rw [e, apply_ite G.cut, apply_ite G.cut, G.cut_univ, G.cut_empty, Score.ge_ind]

variable {G} {F H : Score L} {f g : Ω → ℝ}

namespace Realizes

variable (hf : G.Realizes F f) (hg : G.Realizes H g)

include hf

theorem score_eq : G.score f hf.meas hf.mono = F :=
  Score.ext (funext hf.cut_ge)

theorem cut_preimage {a} (ha : UpperEvent a) :
    G.cut (f ⁻¹' a) = ⨆ t ∈ a, F.ge t := by
  simp only [G.cut_preimage _ hf.meas hf.mono ha, hf.cut_ge]

theorem cut_gt (t : ℝ) : G.cut {ω | t < f ω} = F.gt t := hf.cut_preimage (.Ioi _)

omit [CutOK L] in
theorem event_ge (t : ℝ) : UpperEvent {ω | t ≤ f ω} :=
  .ge hf.meas hf.mono t

omit [CutOK L] in
theorem event_gt (t : ℝ) : UpperEvent {ω | t < f ω} :=
  (UpperEvent.Ioi t).preimage hf.meas hf.mono

omit [CutOK L] in
theorem congr (h : f =ᵐ[G.law] g) (hg : Measurable g) (hm : Monotone g) : G.Realizes F g := by
  refine ⟨hg, hm, fun t => ?_⟩
  rw [← hf.cut_ge]
  apply G.cut_congr (.ge hg hm _) (hf.event_ge _)
  filter_upwards [h] with ω hw using congrArg (t ≤ ·) hw.symm

section
omit [CutOK L]
include hg

theorem le_iff : F ≤ H ↔ f ≤ᵐ[G.law] g := by
  simp only [Score.le_def, ← hf.cut_ge, ← hg.cut_ge,
    G.cut_le_cut_iff (hf.event_ge _) (hg.event_ge _)]
  constructor
  · intro h
    filter_upwards [ae_all_iff.mpr (fun q : ℚ => h q)] with ω hw
    by_contra! he
    obtain ⟨q, hgq, hqf⟩ := exists_rat_btwn he
    exact hgq.not_ge (hw q hqf.le)
  · intro h t
    filter_upwards [h] with ω hw using fun hx => le_trans hx hw

theorem eq_iff : F = H ↔ f =ᵐ[G.law] g := by
  rw [le_antisymm_iff, hf.le_iff hg, hg.le_iff hf]
  exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le, h.ge⟩⟩

end

theorem inRange_iff (a b : ℝ) :
    F.InRange a b ↔ ∀ᵐ ω ∂G.law, f ω ∈ Icc a b := by
  rw [Score.InRange, (G.realizes_constant a).le_iff hf, hf.le_iff (G.realizes_constant b)]
  exact eventually_and.symm

omit hf in
theorem of_gt (hf : Measurable f) (hm : Monotone f)
    (h : ∀ t, G.cut {ω | t < f ω} = F.gt t) : G.Realizes F f := by
  have r := G.realizes_score _ hf hm
  rwa [Score.ext_gt (fun t => (r.cut_gt t).symm.trans (h t))] at r

theorem map (φ : ℝ → ℝ) (hφ : Monotone φ) : G.Realizes (F.map φ hφ) (fun ω => φ (f ω)) := by
  refine of_gt (hφ.measurable.comp hf.meas) (hφ.comp hf.mono) ?_
  intro t
  rw [Score.gt_map]
  exact hf.cut_preimage ((UpperEvent.Ioi t).preimage hφ.measurable hφ)

theorem scale_max (t : ℝ) : G.Realizes (F.scale t) (fun ω => max t 0 * f ω) :=
  hf.map _ _

theorem scale {t : ℝ} (h : 0 ≤ t) : G.Realizes (F.scale t) (fun ω => t * f ω) := by
  simpa only [max_eq_left h] using hf.scale_max t

theorem addConst (t : ℝ) : G.Realizes (F.addConst t) (fun ω => f ω + t) :=
  hf.map _ _

include hg

theorem sup : G.Realizes (F ⊔ H) (fun ω => max (f ω) (g ω)) := by
  refine ⟨hf.meas.max hg.meas, hf.mono.sup hg.mono, fun t => ?_⟩
  rw [Score.ge_sup, ← hf.cut_ge, ← hg.cut_ge, ← G.cut_union (hf.event_ge _) (hg.event_ge _)]
  simp [ofPred_or]

theorem inf : G.Realizes (F ⊓ H) (fun ω => min (f ω) (g ω)) := by
  refine ⟨hf.meas.min hg.meas, hf.mono.inf hg.mono, fun t => ?_⟩
  rw [Score.ge_inf, ← hf.cut_ge, ← hg.cut_ge, ← G.cut_inter (hf.event_ge _) (hg.event_ge _)]
  simp [ofPred_and]

omit hf hg in
private theorem approx {U : Set (ℝ × ℝ)} (h : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U) :
    ∃ q : ℚ × ℚ, ((q.1 : ℝ), (q.2 : ℝ)) ≤ p ∧ ((q.1 : ℝ), (q.2 : ℝ)) ∈ U := by
  obtain ⟨ε, he, hu⟩ := Metric.isOpen_iff.mp h p hp
  have a (x : ℝ) : ∃ q : ℚ, (q : ℝ) ≤ x ∧ dist (q : ℝ) x < ε := by
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_self x he)
    refine ⟨q, hq'.le, ?_⟩
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hq')]
    exact sub_lt_comm.mp hq
  obtain ⟨x, hx, hx'⟩ := a p.1
  obtain ⟨y, hy, hy'⟩ := a p.2
  exact ⟨(x, y), ⟨hx, hy⟩, hu (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hx' hy')⟩

theorem map2 (φ : ℝ × ℝ → ℝ) (hφ : Monotone φ) (hc : Continuous φ) :
    G.Realizes (F.map2 H φ hφ) (fun ω => φ (f ω, g ω)) := by
  have he : Measurable (fun ω => φ (f ω, g ω)) :=
    hc.measurable.comp (hf.meas.prodMk hg.meas)
  have ho : Monotone (fun ω => φ (f ω, g ω)) :=
    fun _ _ h => hφ ⟨hf.mono h, hg.mono h⟩
  refine of_gt he ho (fun t => ?_)
  let s (p : ℝ × ℝ) := {ω | p.1 ≤ f ω} ∩ {ω | p.2 ≤ g ω}
  have hs p : UpperEvent (s p) := (hf.event_ge _).inter (hg.event_ge _)
  have hs' p : G.cut (s p) = F.ge p.1 ⊓ H.ge p.2 := by
    rw [← hf.cut_ge, ← hg.cut_ge]
    exact G.cut_inter (hf.event_ge _) (hg.event_ge _)
  rw [Score.gt_map2]
  apply le_antisymm
  · let c (q : ℚ × ℚ) := ((q.1 : ℝ), (q.2 : ℝ))
    have e : {ω | t < φ (f ω, g ω)} = ⋃ q : {q // t < φ (c q)}, s (c q.val) := by
      ext ω
      rw [mem_iUnion]
      constructor
      · intro h
        obtain ⟨q, hq, hq'⟩ := approx (isOpen_Ioi.preimage hc) (p := (f ω, g ω))
          (show t < _ from h)
        exact ⟨⟨q, hq'⟩, hq⟩
      · rintro ⟨q, hq⟩
        exact q.prop.trans_le (hφ hq)
    rw [e, G.cut_iUnion (fun _ => hs _)]
    exact iSup_le fun q => le_iSup₂_of_le _ q.prop (hs' _).le
  · refine iSup₂_le fun p hp => ?_
    rw [← hs' p]
    exact G.cut_mono (hs p) ((UpperEvent.Ioi _).preimage he ho)
      (fun _ h => hp.trans_le (hφ h))

theorem add : G.Realizes (F + H) (fun ω => f ω + g ω) :=
  hf.map2 hg _ _ (continuous_fst.add continuous_snd)

end Realizes

omit [CutOK L]

theorem realizes_map_iff (φ : Ω → Θ) (hp hm) {k : Θ → ℝ} (hk : Measurable k)
    (hk' : Monotone k) :
    (G.map φ hp hm).Realizes F k ↔ G.Realizes F (fun ω => k (φ ω)) := by
  constructor
  · intro h
    refine ⟨hk.comp hp, hk'.comp hm, fun t => ?_⟩
    simpa only [G.cut_map _ _ _ (.ge hk hk' _), preimage_ofPred_eq] using h.cut_ge t
  · intro h
    refine ⟨hk, hk', fun t => ?_⟩
    rw [G.cut_map _ _ _ (.ge hk hk' _)]
    exact h.cut_ge _

variable {J : Grid Θ L} {K : Grid (Ω × Θ) L}

theorem Realizes.fst (hf : G.Realizes F f) (h : Joint G J K) :
    K.Realizes F (fun p => f p.1) :=
  ⟨hf.meas.comp measurable_fst, hf.mono.comp monotone_fst,
    fun t => (h.cut_fst (hf.event_ge t)).trans (hf.cut_ge _)⟩

theorem Realizes.snd {f : Θ → ℝ} (hf : J.Realizes F f) (h : Joint G J K) :
    K.Realizes F (fun p => f p.2) :=
  ⟨hf.meas.comp measurable_snd, hf.mono.comp monotone_snd,
    fun t => (h.cut_snd (hf.event_ge t)).trans (hf.cut_ge _)⟩

end OAI.NumberTheory.Langlands.Grid
