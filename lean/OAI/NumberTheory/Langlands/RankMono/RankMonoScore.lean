module

public import OAI.NumberTheory.Langlands.RankMono.RankMono
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Grading of flags

Action on scores by monotone rank-scaling maps preserving top and bottom.
Unlike for `RankHom`, grading need not preserve addition of flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankMono

section

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [MetricSpace L] [RankMetric L] [MetricSpace M] [RankMetric M]
  (f : RankMono L M)

theorem lipschitz : LipschitzWith ⟨f.scale, f.scale_nonneg⟩ f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_rdist, dist_eq_rdist]
  exact f.rdist_le x y

theorem continuous : Continuous f := f.lipschitz.continuous

end

open scoped RankMetric

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankMono L M)

theorem map_iSup_of_antitone {ι : Type*} [Preorder ι] [IsCodirectedOrder ι]
    {g : ι → L} (hg : Antitone g) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty, iSup_of_empty, map_bot]
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  exact tendsto_nhds_unique ((f.continuous.tendsto _).comp (tendsto_atBot_iSup hg))
    (tendsto_atBot_iSup (f.monotone.comp_antitone hg))

/-- Action on flags, applying the map to each cut. -/
def mapScore (F : Score L) : Score M :=
  letI := Ranked.metricSpace L
  letI := Ranked.metricSpace M
  F.push f f.monotone f.continuous f.map_bot f.map_top

variable (F : Score L)

@[simp] theorem ge_mapScore (t : ℝ) :
    (f.mapScore F).ge t = f (F.ge t) := rfl

@[simp] theorem gt_mapScore (t : ℝ) :
    (f.mapScore F).gt t = f (F.gt t) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  exact F.gt_push t

@[simp] theorem mapScore_id : (id L).mapScore F = F := rfl

@[simp] theorem mapScore_comp {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N]
    (g : RankMono M N) :
    (g.comp f).mapScore F = g.mapScore (f.mapScore F) := rfl

theorem monotone_mapScore : Monotone f.mapScore := fun _ _ h t => f.monotone (h t)

@[simp] theorem mapScore_constant (c : ℝ) :
    f.mapScore (.constant c) = .constant c := by
  ext t
  simp only [ge_mapScore, Score.ge_constant]
  split_ifs <;> simp

@[simp] theorem mapScore_zero : f.mapScore 0 = 0 := f.mapScore_constant 0

@[simp] theorem mapScore_ind (x : L) :
    f.mapScore (.ind x) = .ind (f x) := by
  ext t
  simp only [ge_mapScore, Score.ge_ind]
  split_ifs <;> simp

@[simp] theorem mapScore_map (φ : ℝ → ℝ) (hφ : Monotone φ) :
    f.mapScore (F.map φ hφ) = (f.mapScore F).map φ hφ := by
  refine Score.ext_gt fun t => ?_
  rw [gt_mapScore, F.gt_map, Score.gt_map, iSup_subtype', iSup_subtype']
  exact f.map_iSup_of_antitone fun _ _ h => F.ge_antitone h

@[simp] theorem mapScore_scale (c : ℝ) :
    f.mapScore (F.scale c) = (f.mapScore F).scale c := f.mapScore_map ..

@[simp] theorem mapScore_addConst (c : ℝ) :
    f.mapScore (F.addConst c) = (f.mapScore F).addConst c := f.mapScore_map ..

end OAI.NumberTheory.Langlands.RankMono
