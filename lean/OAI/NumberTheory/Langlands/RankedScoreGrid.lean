module

public import OAI.NumberTheory.Langlands.Grid.GridJoint
public import OAI.NumberTheory.Langlands.ScoreRealize
public import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# One- and two-score grids

Every pair of scored flags can be simultaneously represented on a grid. Its measure
is the pair law, which in particular exists. We give integral formulas for moments,
pairings and distances in any simultaneous representation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem UpperEvent.real_cases {s : Set ℝ} (hs : UpperEvent s) :
    s = ∅ ∨ s = Set.univ ∨ (∃ x, s = Set.Ici x) ∨ ∃ x, s = Set.Ioi x := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact Or.inl rfl
  right
  by_cases hb : BddBelow s
  · right
    by_cases h : sInf s ∈ s
    · exact Or.inl ⟨sInf s, Subset.antisymm (fun _ hx => csInf_le hb hx) (hs.upper.Ici_subset h)⟩
    · right
      refine ⟨sInf s, Subset.antisymm (fun _ hx => (csInf_le hb hx).lt_of_ne ?_) ?_⟩
      · rintro he; exact h (he.symm ▸ hx)
      · intro x hx
        obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
        exact hs.upper hyx.le hy
  · left
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hb x
    exact hs.upper hyx.le hy

namespace Score

variable (F H : Score L)

omit [Ranked L] [CutOK L] in
private theorem iSup_Ici_ge (t : ℝ) : (⨆ x ∈ Ici t, F.ge x) = F.ge t :=
  le_antisymm (iSup₂_le fun _ hx => F.ge_antitone hx) (le_iSup₂_of_le t self_mem_Ici le_rfl)

/-- The one-score grid. -/
def grid : Grid ℝ L :=
  let c (s : Set ℝ) := ⨆ t ∈ s, F.ge t
  have hc : Monotone c := fun _ _ h => iSup₂_le fun t ht => le_iSup₂_of_le t (h ht) le_rfl
  Grid.of F.law c
    (fun hs ht => by
      rcases hs.upper.total ht.upper with h|h
      · rw [union_eq_self_of_subset_left h, sup_eq_right.mpr (hc h)]
      · rw [union_eq_self_of_subset_right h, sup_eq_left.mpr (hc h)])
    (fun hs ht => by
      rcases hs.upper.total ht.upper with h|h
      · rw [inter_eq_self_of_subset_left h, inf_eq_left.mpr (hc h)]
      · rw [inter_eq_self_of_subset_right h, inf_eq_right.mpr (hc h)])
    (by simp [c])
    (fun hs => by
      rcases hs.real_cases with rfl|rfl|⟨x, rfl⟩|⟨x, rfl⟩
      · simp [c]
      · simp [c]
      · simp [c, iSup_Ici_ge]
      · exact (F.law_real_Ioi x).symm)

@[simp] theorem law_grid : F.grid.law = F.law := rfl

theorem cut_grid {s} (hs : UpperEvent s) : F.grid.cut s = ⨆ t ∈ s, F.ge t := by
  simp [grid, Grid.of, hs]

@[simp] theorem cut_grid_Ici (t : ℝ) : F.grid.cut (Ici t) = F.ge t :=
  (F.cut_grid (.Ici _)).trans (iSup_Ici_ge F t)

@[simp] theorem cut_grid_Ioi (t : ℝ) : F.grid.cut (Ioi t) = F.gt t :=
  F.cut_grid (.Ioi _)

theorem realizes : F.grid.Realizes F (fun x => x) :=
  ⟨measurable_id, monotone_id, F.cut_grid_Ici⟩

theorem exists_joint : ∃ K, Grid.Joint F.grid H.grid K :=
  Grid.exists_joint ⟨fun _ => F.grid.compatible_of_chain _, fun _ => H.grid.compatible_of_chain _⟩

/-- The two-score grid. -/
def pairGrid : Grid (ℝ × ℝ) L := (F.exists_joint H).choose

theorem joint_pairGrid : Grid.Joint F.grid H.grid (F.pairGrid H) :=
  (F.exists_joint H).choose_spec

theorem realizes_fst : (F.pairGrid H).Realizes F Prod.fst :=
  F.realizes.fst (F.joint_pairGrid H)

theorem realizes_snd : (F.pairGrid H).Realizes H Prod.snd :=
  H.realizes.snd (F.joint_pairGrid H)

theorem isPairLaw_pairGrid : F.IsPairLaw H (F.pairGrid H).law := by
  refine ⟨by infer_instance, fun s t => ?_⟩
  rw [← Grid.rk_cut _ (.prod (.Ici _) (.Ici _)),
    (F.joint_pairGrid H).cut_prod (.Ici _) (.Ici _), F.cut_grid_Ici, H.cut_grid_Ici]

theorem isPairLaw : F.IsPairLaw H (F.pairLaw H) :=
  F.isPairLaw_of_exists H ⟨_, F.isPairLaw_pairGrid H⟩

theorem measure_ext_Ici_prod {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ s t, μ (Ici s ×ˢ Ici t) = ν (Ici s ×ˢ Ici t)) : μ = ν := by
  have hg : MeasurableSpace.generateFrom (range Ici) = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Ici ℝ).symm
  have hs : IsCountablySpanning (range (Ici (α := ℝ))) := by
    refine ⟨fun n => Ici (-(n : ℝ)), fun n => ⟨_, rfl⟩, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion.mpr ⟨n, neg_le.mp hn.le⟩
  obtain ⟨B, hB, hB'⟩ := hs.prod hs
  refine Measure.ext_of_generateFrom_of_iUnion _ B (generateFrom_eq_prod hg hg hs hs).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) hB' hB (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  exact h s t

theorem pairLaw_unique {μ} (h : F.IsPairLaw H μ) : F.pairLaw H = μ := by
  have : IsFiniteMeasure μ := h.1
  refine measure_ext_Ici_prod fun s t => ?_
  rw [← ofReal_measureReal (μ := F.pairLaw H), ← ofReal_measureReal (μ := μ),
    h.2, (F.isPairLaw H).2]

@[simp] theorem law_pairGrid : (F.pairGrid H).law = F.pairLaw H :=
  (F.pairLaw_unique H (F.isPairLaw_pairGrid H)).symm

@[simp] theorem pairLaw_real_Ici_prod_Ici (s t : ℝ) :
    (F.pairLaw H).real (Ici s ×ˢ Ici t) = rk (F.ge s ⊓ H.ge t) :=
  (F.isPairLaw H).2 s t

@[simp] theorem pairLaw_real_univ : (F.pairLaw H).real univ = rk (⊤ : L) := by
  rw [← F.law_pairGrid H]
  exact (F.pairGrid H).total

theorem grid_unique {G : Grid ℝ L} (h : G.Realizes F (fun x => x)) : G = F.grid := by
  apply Grid.ext_tests (fun q : ℚ => Ici (q : ℝ)) (fun _ => .Ici _)
  · intro x y hxy
    by_contra! he
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn he
    exact hq.not_ge (hxy q hq'.le)
  · intro q
    exact (h.cut_ge _).trans (F.realizes.cut_ge _).symm

theorem pairGrid_unique {G : Grid (ℝ × ℝ) L}
    (h : G.Realizes F Prod.fst) (h' : G.Realizes H Prod.snd) :
    G = F.pairGrid H := by
  let f : ℚ ⊕ ℚ → Set (ℝ × ℝ) := Sum.elim
    (fun q => {p | (q : ℝ) ≤ p.1})
    (fun q => {p | (q : ℝ) ≤ p.2})
  apply Grid.ext_tests f
  · rintro (q|q)
    · exact h.event_ge _
    · exact h'.event_ge _
  · intro x y hh
    constructor
    · by_contra! he
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn he
      exact hq.not_ge (hh (.inl q) hq'.le)
    · by_contra! he
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn he
      exact hq.not_ge (hh (.inr q) hq'.le)
  · rintro (q|q)
    · exact (h.cut_ge q).trans ((F.realizes_fst H).cut_ge q).symm
    · exact (h'.cut_ge q).trans ((F.realizes_snd H).cut_ge q).symm

end Score

namespace Grid.Realizes

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}
  {F H : Score L} {f g : Ω → ℝ}
  (hf : G.Realizes F f) (hg : G.Realizes H g)

include hf

theorem grid : F.grid = G.map f hf.meas hf.mono := by
  symm
  apply F.grid_unique
  exact (realizes_map_iff _ _ _ measurable_id monotone_id).mpr hf

theorem law : F.law = G.law.map f := congrArg Grid.law hf.grid

theorem l1_iff : F.L1 ↔ Integrable f G.law := by
  rw [Score.L1, hf.law]
  exact integrable_map_measure measurable_id.aestronglyMeasurable hf.meas.aemeasurable

theorem l2_iff : F.L2 ↔ Integrable (fun x => (f x) ^ 2) G.law := by
  rw [Score.L2, hf.law]
  exact integrable_map_measure (measurable_id'.pow_const 2).aestronglyMeasurable
    hf.meas.aemeasurable

theorem mean : F.mean = ∫ x, f x ∂G.law := by
  rw [Score.mean, hf.law]
  exact integral_map hf.meas.aemeasurable measurable_id.aestronglyMeasurable

include hg

theorem pairGrid :
    F.pairGrid H = G.map (fun x => (f x, g x)) (hf.meas.prodMk hg.meas)
      (fun _ _ h => by exact ⟨hf.mono h, hg.mono h⟩) := by
  symm
  apply F.pairGrid_unique H
  · exact (realizes_map_iff _ _ _ measurable_fst monotone_fst).mpr hf
  · exact (realizes_map_iff _ _ _ measurable_snd monotone_snd).mpr hg

theorem pairLaw : F.pairLaw H = G.law.map (fun x => (f x, g x)) := by
  rw [← Score.law_pairGrid, hf.pairGrid hg]
  rfl

theorem pair : F.pair H = ∫ x, f x * g x ∂G.law := by
  rw [Score.pair, hf.pairLaw hg]
  exact integral_map (hf.meas.prodMk hg.meas).aemeasurable
    (measurable_fst.mul measurable_snd).aestronglyMeasurable

theorem d1 : F.d1 H = ∫ x, |f x - g x| ∂G.law := by
  rw [Score.d1, hf.pairLaw hg]
  exact integral_map (hf.meas.prodMk hg.meas).aemeasurable
    (continuous_fst.sub continuous_snd).abs.measurable.aestronglyMeasurable

theorem d2 : F.d2 H = Real.sqrt (∫ x, (f x - g x) ^ 2 ∂G.law) := by
  rw [Score.d2, hf.pairLaw hg]
  exact congrArg _ (integral_map (hf.meas.prodMk hg.meas).aemeasurable
    ((measurable_fst.sub measurable_snd).pow_const 2).aestronglyMeasurable)

end OAI.NumberTheory.Langlands.Grid.Realizes
