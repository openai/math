module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
public import OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Read
public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Probe

/-!
## A common descending score grid for all probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open MeasureTheory Set
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

variable (D)

lemma exists_grid :
    ∃ g : Levels, range g ⊆ Icc (-M p) (M p) ∧ ∀ l, g.Supports (D.probe l) := by
  obtain ⟨g,s⟩ := exists_common_levels (show ∀ l, Simple (D.probe l) from D.step)
  obtain ⟨b,hb⟩ := Levels.exists_range
    (((finite_range g).inter_of_left (Icc (-M p) (M p))).insert 0)
    (insert_nonempty ..)
  refine ⟨b, hb.symm ▸ insert_subset (by simp [(M_pos p).le]) inter_subset_right, fun l => ?_⟩
  obtain ⟨_,hs,hx,-⟩ := exists_maxFlat_pair (D.probe l) (D.probe l)
  obtain ⟨μ,m⟩ := hs.scores
  apply Levels.supports_of_ae
  have e := m.map_eval hx
  rw [ENNReal.ofReal_one, one_smul] at e
  have mea : Measurable (fun ω : F L → ℝ => ω (D.probe l)) := measurable_pi_apply _
  rw [← e, ae_map_iff (p := fun x => x ∈ range b) mea.aemeasurable
      (finite_range b).measurableSet, hb]
  filter_upwards [(s l).score_mem m hx, m.ae_cap hs hx (D.probe_bound l)]
    with ω h h' using Or.inr ⟨h,h'⟩

def grid := D.exists_grid.choose

lemma grid_supports (l) : D.grid.Supports (D.probe l) :=
  D.exists_grid.choose_spec.2 l

abbrev count := D.grid.n + 1
abbrev Slot := Fin D.count

def score (j : D.Slot) := D.grid j.rev

lemma bound (j) : D.score j ∈ Icc (-M p) (M p) :=
  D.exists_grid.choose_spec.1 (mem_range_self _)

lemma score_anti : StrictAnti D.score :=
  D.grid.strictMono.comp_strictAnti Fin.rev_strictAnti

def slot (t : ℝ) : D.Slot := (D.grid.index t).rev

lemma slot_measurable : Measurable D.slot := by
  refine Antitone.measurable fun x y h => Fin.rev_strictAnti.antitone ?_
  rw [Levels.le_index]
  exact (D.grid.le_index.mp le_rfl).trans (max_le_max_left _ h)

lemma score_slot {t} (ht : t ∈ range D.grid) : D.score (D.slot t) = t := by
  obtain ⟨i,rfl⟩ := ht
  rw [score, slot, Fin.rev_rev]
  apply le_antisymm
  · simpa [max_eq_right (D.grid.lo_le i)] using (D.grid.le_index (t := D.grid i)).mp le_rfl
  · exact D.grid.strictMono.monotone (D.grid.le_index.mpr (le_max_right ..))

lemma ae_score {l S μ} (m : ScoreLaw S μ) (h : D.probe l ∈ S) :
    ∀ᵐ ω ∂μ, ω (D.probe l) = D.score (D.slot (ω (D.probe l))) :=
  ((D.grid_supports l).score_mem m h).mono (fun _ hx => (D.score_slot hx).symm)

abbrev Edge := Fin (D.count + 1)

/-- Root cut chain. -/
def wall : D.Edge → L :=
  Fin.cases ⊥ (fun j => cut (D.probe none) (D.score j))

@[simp] lemma wall_zero : D.wall 0 = ⊥ := rfl

lemma wall_succ (j : D.Slot) :
    D.wall j.succ = cut (D.probe none) (D.score j) := Fin.cases_succ ..

@[simp] lemma wall_last : D.wall (Fin.last _) = ⊤ := by
  change D.wall (Fin.last _).succ = _
  rw [wall_succ, score, Fin.rev_last]
  exact (D.grid_supports _).lo le_rfl

lemma wall_mono : Monotone D.wall := by
  intro j
  induction j using Fin.cases with
  | zero => exact fun _ _ => bot_le
  | succ j =>
    intro k h
    induction k using Fin.cases with
    | zero => simp at h
    | succ k =>
      rw [wall_succ, wall_succ]
      exact antitone_cut _ (D.score_anti.antitone (Fin.succ_le_succ_iff.mp h))

lemma wall_mem (j) : D.wall j ∈ D.base := by
  induction j using Fin.cases with
  | zero => exact D.base.bot_mem
  | succ j => rw [wall_succ]; exact D.probe_lives _ _

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
