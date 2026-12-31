module

public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Scored flags

P1 ambient:flags; P7 Wflag:sec:AR2. We use both closed and strict upper levels.
This file defines basic operations, by formulas on levels. For measures, see
`ScoreLaw`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands

/-- A decreasing, left-continuous family of cuts with proper endpoints. -/
@[ext] structure Score (L : Type*) [CompleteLattice L] where
  ge : ℝ → L
  ge_eq (t : ℝ) : ge t = ⨅ s, ⨅ (_ : s < t), ge s
  iSup_ge_eq_top : (⨆ t, ge t) = ⊤
  iInf_ge_eq_bot : (⨅ t, ge t) = ⊥

namespace Score

attribute [simp] iSup_ge_eq_top iInf_ge_eq_bot

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]
variable (F G : Score L) {s t : ℝ}

/-- Strict upper cut. -/
def gt (t : ℝ) : L := ⨆ s, ⨆ (_ : t < s), F.ge s

theorem ge_antitone : Antitone F.ge := by
  intro s t h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  rw [F.ge_eq t]
  exact iInf₂_le s h

theorem ge_le_gt (h : s < t) : F.ge t ≤ F.gt s :=
  le_iSup₂ (f := fun t (_ : s < t) => F.ge t) t h

theorem gt_le_ge (t : ℝ) : F.gt t ≤ F.ge t := iSup₂_le fun _ h => F.ge_antitone h.le

theorem gt_antitone : Antitone F.gt :=
  fun _ _ h => iSup₂_le fun _ h' => F.ge_le_gt (h.trans_lt h')

theorem gt_eq (t : ℝ) : F.gt t = ⨆ s, ⨆ (_ : t < s), F.gt s := by
  refine le_antisymm (iSup₂_le fun s h => ?_) (iSup₂_le fun s h => F.gt_antitone h.le)
  obtain ⟨u,hu,hu'⟩ := exists_between h
  exact le_iSup₂_of_le u hu (F.ge_le_gt hu')

theorem ge_eq_iInf_gt (t : ℝ) : F.ge t = ⨅ s, ⨅ (_ : s < t), F.gt s := by
  refine le_antisymm (le_iInf₂ fun s h => F.ge_le_gt h) ?_
  rw [F.ge_eq]
  exact iInf₂_mono fun s _ => F.gt_le_ge s

@[simp] theorem iSup_gt_eq_top : (⨆ t, F.gt t) = ⊤ := by
  apply top_unique
  rw [← F.iSup_ge_eq_top]
  refine iSup_le fun t => ?_
  obtain ⟨s,h⟩ := exists_lt t
  exact le_iSup_of_le s (F.ge_le_gt h)

@[simp] theorem iInf_gt_eq_bot : (⨅ t, F.gt t) = ⊥ := by
  apply bot_unique
  rw [← F.iInf_ge_eq_bot]
  exact iInf_mono F.gt_le_ge

instance : PartialOrder (Score L) :=
  PartialOrder.lift Score.ge (fun _ _ h => Score.ext h)

variable {F G} in
theorem le_def : F ≤ G ↔ ∀ t, F.ge t ≤ G.ge t := Iff.rfl

variable {F G} in
theorem le_iff_gt : F ≤ G ↔ ∀ t, F.gt t ≤ G.gt t := by
  refine ⟨fun h _ => iSup₂_mono fun t _ => h t, fun h t => ?_⟩
  rw [ge_eq_iInf_gt, ge_eq_iInf_gt]
  exact iInf₂_mono fun t _ => h t

variable {F G} in
theorem ext_gt (h : ∀ t, F.gt t = G.gt t) : F = G :=
  le_antisymm (le_iff_gt.mpr fun t => (h t).le) (le_iff_gt.mpr fun t => (h t).ge)

/-- Build a score by left regularization. -/
def ofAntitone (f : ℝ → L) (hf : Antitone f) (hs : (⨆ t, f t) = ⊤) (hi : (⨅ t, f t) = ⊥) :
    Score L where
  ge t := ⨅ s, ⨅ (_ : s < t), f s
  ge_eq t := by
    refine le_antisymm (le_iInf₂ fun _ h => le_iInf₂ fun s h' => iInf₂_le (f := fun s (_ : s < t) => f s) s (h'.trans h))
      (le_iInf₂ fun s h => ?_)
    obtain ⟨u,hu,hu'⟩ := exists_between h
    exact iInf₂_le_of_le u hu' (iInf₂_le s hu)
  iSup_ge_eq_top := by
    apply top_unique
    rw [← hs]
    exact iSup_mono fun _ => le_iInf₂ fun _ h => hf h.le
  iInf_ge_eq_bot := by
    apply bot_unique
    rw [← hi]
    refine le_iInf fun s => ?_
    obtain ⟨u,hu⟩ := exists_gt s
    exact iInf_le_of_le u (iInf₂_le s hu)

theorem gt_ofAntitone {f : ℝ → L} {hf hs hi} (t : ℝ) :
    (ofAntitone f hf hs hi).gt t = ⨆ s, ⨆ (_ : t < s), f s := by
  refine le_antisymm (iSup₂_le fun s h => ?_)
    (iSup₂_mono fun _ _ => le_iInf₂ fun _ h => hf h.le)
  obtain ⟨u,hu,hu'⟩ := exists_between h
  exact le_iSup₂_of_le u hu (iInf₂_le u hu')

/-- Constant weight. -/
def constant (c : ℝ) : Score L where
  ge t := if t ≤ c then ⊤ else ⊥
  ge_eq t := by
    by_cases h : t ≤ c
    · rw [ite_eq_left h]
      exact (top_unique (le_iInf₂ fun _ h' => by rw [ite_eq_left (h'.le.trans h)])).symm
    · rw [ite_eq_right h]
      obtain ⟨s,hs,hs'⟩ := exists_between (not_le.mp h)
      exact (bot_unique (iInf₂_le_of_le s hs' (by rw [ite_eq_right hs.not_ge]))).symm
  iSup_ge_eq_top := top_unique (le_iSup_of_le c (by rw [ite_eq_left le_rfl]))
  iInf_ge_eq_bot := by
    obtain ⟨t,h⟩ := exists_gt c
    exact bot_unique (iInf_le_of_le t (by rw [ite_eq_right h.not_ge]))

@[simp] theorem ge_constant (c t : ℝ) : (constant (L := L) c).ge t = if t ≤ c then ⊤ else ⊥ :=
  rfl

instance : Zero (Score L) := ⟨constant 0⟩

theorem zero_def : (0 : Score L) = constant 0 := rfl

/-- Membership score. -/
def ind (x : L) : Score L where
  ge t := if t ≤ 0 then ⊤ else if t ≤ 1 then x else ⊥
  ge_eq t := by
    rcases le_or_gt t 0 with ht | ht
    · rw [ite_eq_left ht]
      exact (top_unique (le_iInf₂ fun _ h => by rw [ite_eq_left (h.le.trans ht)])).symm
    rw [ite_eq_right ht.not_ge]
    rcases le_or_gt t 1 with h | h
    · rw [ite_eq_left h]
      refine le_antisymm (le_iInf₂ fun s hs => ?_) ?_
      · rw [ite_eq_left (hs.le.trans h)]
        split <;> simp
      obtain ⟨s,hs,hs'⟩ := exists_between ht
      exact iInf₂_le_of_le s hs' (by rw [ite_eq_right hs.not_ge, ite_eq_left (hs'.le.trans h)])
    rw [ite_eq_right h.not_ge]
    obtain ⟨s,hs,hs'⟩ := exists_between h
    exact (bot_unique (iInf₂_le_of_le s hs' (by
      rw [ite_eq_right (zero_le_one.trans_lt hs).not_ge, ite_eq_right hs.not_ge]))).symm
  iSup_ge_eq_top := top_unique (le_iSup_of_le 0 (by rw [ite_eq_left le_rfl]))
  iInf_ge_eq_bot := by
    obtain ⟨t,h⟩ := exists_gt (1 : ℝ)
    exact bot_unique (iInf_le_of_le t (by rw [ite_eq_right (zero_le_one.trans_lt h).not_ge, ite_eq_right h.not_ge]))

@[simp] theorem ge_ind (x : L) (t : ℝ) :
    (ind x).ge t = if t ≤ 0 then ⊤ else if t ≤ 1 then x else ⊥ := rfl

/-- Score weights in a closed interval. -/
def InRange (a b : ℝ) : Prop := constant a ≤ F ∧ F ≤ constant b

def Bounded : Prop := ∃ a b : ℝ, F.InRange a b

/-- Finite-step score. -/
def FiniteStep : Prop := (range F.ge).Finite

/-- Monotone change of scores (even discontinuous). -/
def map (φ : ℝ → ℝ) (hφ : Monotone φ) : Score L :=
  ofAntitone (fun t => ⨆ s, ⨆ (_ : t < φ s), F.ge s)
    (fun _ _ h => iSup₂_le fun s hs => le_iSup₂_of_le s (h.trans_lt hs) le_rfl)
    (by
      apply top_unique
      rw [← F.iSup_ge_eq_top]
      refine iSup_le fun s => ?_
      obtain ⟨t,h⟩ := exists_lt (φ s)
      exact le_iSup_of_le t (le_iSup₂_of_le s h le_rfl))
    (by
      apply bot_unique
      rw [← F.iInf_ge_eq_bot]
      refine le_iInf fun s => iInf_le_of_le (φ s) (iSup₂_le fun t h => ?_)
      exact F.ge_antitone (lt_of_not_ge (fun ht => h.not_ge (hφ ht))).le)

theorem gt_map (φ : ℝ → ℝ) (hφ : Monotone φ) (t : ℝ) :
    (F.map φ hφ).gt t = ⨆ s, ⨆ (_ : t < φ s), F.ge s := by
  unfold map
  erw [gt_ofAntitone]
  refine le_antisymm (iSup₂_le fun _ h => iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_)
  · exact le_iSup₂_of_le s (lt_trans h hs) le_rfl
  · obtain ⟨v,hv,hv'⟩ := exists_between hs
    exact le_iSup₂_of_le v hv (le_iSup₂_of_le s hv' le_rfl)

/-- Scale scores (clamp parameter below at zero). -/
def scale (t : ℝ) : Score L := F.map (max t 0 * ·) fun _ _ h =>
  mul_le_mul_of_nonneg_left h (le_max_right ..)

def addConst (t : ℝ) : Score L := F.map (· + t) fun _ _ h => add_le_add h le_rfl

section Limits

open scoped RankMetric

variable [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]

theorem tendsto_ge_atBot : Tendsto F.ge atBot (𝓝 ⊤) := by
  simpa using tendsto_atBot_iSup F.ge_antitone

theorem tendsto_ge_atTop : Tendsto F.ge atTop (𝓝 ⊥) := by
  simpa using tendsto_atTop_iInf F.ge_antitone

theorem tendsto_gt_atBot : Tendsto F.gt atBot (𝓝 ⊤) := by
  simpa using tendsto_atBot_iSup F.gt_antitone

theorem tendsto_gt_atTop : Tendsto F.gt atTop (𝓝 ⊥) := by
  simpa using tendsto_atTop_iInf F.gt_antitone

theorem tendsto_nhdsLT_iInf {f : ℝ → L} (hf : Antitone f) (t : ℝ) :
    Tendsto f (𝓝[<] t) (𝓝 (⨅ s < t, f s)) := by
  rw [← map_coe_Iio_atTop, tendsto_map'_iff, iInf_subtype']
  exact tendsto_atTop_iInf (fun _ _ h => hf h)

theorem tendsto_nhdsGT_iSup {f : ℝ → L} (hf : Antitone f) (t : ℝ) :
    Tendsto f (𝓝[>] t) (𝓝 (⨆ s > t, f s)) := by
  rw [← map_coe_Ioi_atBot, tendsto_map'_iff, iSup_subtype']
  exact tendsto_atBot_iSup (fun _ _ h => hf h)

theorem tendsto_ge_left (t : ℝ) : Tendsto F.ge (𝓝[<] t) (𝓝 (F.ge t)) := by
  rw [ge_eq]
  exact tendsto_nhdsLT_iInf F.ge_antitone t

theorem tendsto_ge_right (t : ℝ) : Tendsto F.ge (𝓝[>] t) (𝓝 (F.gt t)) :=
  tendsto_nhdsGT_iSup F.ge_antitone t

theorem tendsto_gt_left (t : ℝ) : Tendsto F.gt (𝓝[<] t) (𝓝 (F.ge t)) := by
  rw [ge_eq_iInf_gt]
  exact tendsto_nhdsLT_iInf F.gt_antitone t

theorem tendsto_gt_right (t : ℝ) : Tendsto F.gt (𝓝[>] t) (𝓝 (F.gt t)) := by
  rw [gt_eq]
  exact tendsto_nhdsGT_iSup F.gt_antitone t

/-- Build from an antitone function and its limits in the rank metric. -/
def ofLimits (f : ℝ → L) (hf : Antitone f)
    (hl : ∀ t, Tendsto f (𝓝[<] t) (𝓝 (f t)))
    (hb : Tendsto f atBot (𝓝 ⊤))
    (ht : Tendsto f atTop (𝓝 ⊥)) : Score L where
  ge := f
  ge_eq t := tendsto_nhds_unique (hl t) (tendsto_nhdsLT_iInf hf t)
  iSup_ge_eq_top := tendsto_nhds_unique (tendsto_atBot_iSup hf) hb
  iInf_ge_eq_bot := tendsto_nhds_unique (tendsto_atTop_iInf hf) ht

end Limits

section Push

variable [Ranked L] [CutOK L] [Ranked M] [CutOK M]
variable [MetricSpace L] [RankMetric L] [MetricSpace M] [RankMetric M]

/-- Continuous monotone transform of levels preserving endpoints. -/
def push (f : L → M) (hf : Monotone f) (hc : Continuous f)
    (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤) : Score M :=
  ofLimits (fun t => f (F.ge t)) (fun _ _ h => hf (F.ge_antitone h))
    (fun t => (hc.tendsto _).comp (F.tendsto_ge_left t))
    (by rw [← ht]; exact (hc.tendsto _).comp F.tendsto_ge_atBot)
    (by rw [← hb]; exact (hc.tendsto _).comp F.tendsto_ge_atTop)

@[simp] theorem ge_push {f : L → M} {hf hc hb ht} (t : ℝ) :
    (F.push f hf hc hb ht).ge t = f (F.ge t) := rfl

@[simp] theorem gt_push {f : L → M} {hf hc hb ht} (t : ℝ) :
    (F.push f hf hc hb ht).gt t = f (F.gt t) :=
  tendsto_nhds_unique ((F.push f hf hc hb ht).tendsto_ge_right t)
    ((hc.tendsto _).comp (F.tendsto_ge_right t))

end Push

section Bin

open scoped RankMetric

variable [Ranked L] [CutOK L]

instance : Lattice (Score L) where
  sup F G :=
    letI := Ranked.metricSpace L
    ofLimits (fun t => F.ge t ⊔ G.ge t)
      (fun _ _ h => sup_le_sup (F.ge_antitone h) (G.ge_antitone h))
      (fun t => (F.tendsto_ge_left t).sup_nhds (G.tendsto_ge_left t))
      (by simpa using F.tendsto_ge_atBot.sup_nhds G.tendsto_ge_atBot)
      (by simpa using F.tendsto_ge_atTop.sup_nhds G.tendsto_ge_atTop)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' t := sup_le (h t) (h' t)
  inf F G :=
    letI := Ranked.metricSpace L
    ofLimits (fun t => F.ge t ⊓ G.ge t)
      (fun _ _ h => inf_le_inf (F.ge_antitone h) (G.ge_antitone h))
      (fun t => (F.tendsto_ge_left t).inf_nhds (G.tendsto_ge_left t))
      (by simpa using F.tendsto_ge_atBot.inf_nhds G.tendsto_ge_atBot)
      (by simpa using F.tendsto_ge_atTop.inf_nhds G.tendsto_ge_atTop)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' t := le_inf (h t) (h' t)

@[simp] theorem ge_sup (t : ℝ) : (F ⊔ G).ge t = F.ge t ⊔ G.ge t := rfl
@[simp] theorem ge_inf (t : ℝ) : (F ⊓ G).ge t = F.ge t ⊓ G.ge t := rfl

@[simp] theorem gt_sup (t : ℝ) : (F ⊔ G).gt t = F.gt t ⊔ G.gt t := by
  let := Ranked.metricSpace L
  exact tendsto_nhds_unique ((F ⊔ G).tendsto_ge_right t)
    ((F.tendsto_ge_right t).sup_nhds (G.tendsto_ge_right t))

@[simp] theorem gt_inf (t : ℝ) : (F ⊓ G).gt t = F.gt t ⊓ G.gt t := by
  let := Ranked.metricSpace L
  exact tendsto_nhds_unique ((F ⊓ G).tendsto_ge_right t)
    ((F.tendsto_ge_right t).inf_nhds (G.tendsto_ge_right t))

/-- Continuous monotone transform on joint scores. Continuity is used to
identify the result on the joint law; the definition (by upper quadrants)
only asks for monotonicity. -/
def map2 (φ : ℝ × ℝ → ℝ) (hφ : Monotone φ) : Score L :=
  ofAntitone (fun t => ⨆ p : ℝ × ℝ, ⨆ (_ : t < φ p), F.ge p.1 ⊓ G.ge p.2)
    (fun _ _ h => iSup₂_le fun p hp => le_iSup₂_of_le p (h.trans_lt hp) le_rfl)
    (by
      apply top_unique
      rw [← (F ⊓ G).iSup_ge_eq_top]
      refine iSup_le fun s => ?_
      obtain ⟨t,h⟩ := exists_lt (φ (s,s))
      exact le_iSup_of_le t (le_iSup₂_of_le (s,s) h le_rfl))
    (by
      apply bot_unique
      rw [← (F ⊔ G).iInf_ge_eq_bot]
      refine le_iInf fun s => iInf_le_of_le (φ (s,s)) (iSup₂_le fun p hp => ?_)
      rw [ge_sup]
      rcases le_or_gt s p.1 with h|h
      · exact inf_le_left.trans ((F.ge_antitone h).trans le_sup_left)
      rcases le_or_gt s p.2 with h'|h'
      · exact inf_le_right.trans ((G.ge_antitone h').trans le_sup_right)
      exact (hp.not_ge (hφ ⟨h.le,h'.le⟩)).elim)

theorem gt_map2 (φ : ℝ × ℝ → ℝ) (hφ : Monotone φ) (t : ℝ) :
    (F.map2 G φ hφ).gt t = ⨆ p : ℝ × ℝ, ⨆ (_ : t < φ p), F.ge p.1 ⊓ G.ge p.2 := by
  unfold map2
  erw [gt_ofAntitone]
  refine le_antisymm (iSup₂_le fun _ h => iSup₂_le fun p hp => ?_) (iSup₂_le fun p hp => ?_)
  · exact le_iSup₂_of_le p (lt_trans h hp) le_rfl
  · obtain ⟨v,hv,hv'⟩ := exists_between hp
    exact le_iSup₂_of_le v hv (le_iSup₂_of_le p hv' le_rfl)

instance : Add (Score L) where
  add F G := F.map2 G (fun p => p.1 + p.2) fun _ _ h => add_le_add h.1 h.2

theorem gt_add (t : ℝ) :
    (F + G).gt t = ⨆ p : ℝ × ℝ, ⨆ (_ : t < p.1 + p.2), F.ge p.1 ⊓ G.ge p.2 :=
  gt_map2 ..

end Bin

end OAI.NumberTheory.Langlands.Score
