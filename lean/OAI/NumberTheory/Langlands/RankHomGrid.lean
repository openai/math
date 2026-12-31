module

public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Grids and laws under rank-scaled homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {L M N Ω Θ : Type*}
  [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
  [Preorder Ω] [MeasurableSpace Ω] [Preorder Θ] [MeasurableSpace Θ]
  (f : RankHom L M) (G : Grid Ω L)

namespace RankHom

/-- Change lattice of a grid. -/
def mapGrid : Grid Ω M where
  law := ENNReal.ofReal f.scale • G.law
  finiteLaw := ⟨by
    rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  cut s := f (G.cut s)
  cut_union hs ht := by rw [G.cut_union hs ht, map_sup]
  cut_inter hs ht := by rw [G.cut_inter hs ht, map_inf]
  cut_univ := by simp
  rk_cut hs := by
    rw [rk_apply, G.rk_cut hs, measureReal_def, measureReal_def, Measure.smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal f.scale_nonneg]
  cut_invalid hs := by rw [G.cut_invalid hs, map_bot]

@[simp] theorem cut_mapGrid (s) : (f.mapGrid G).cut s = f (G.cut s) := rfl

@[simp] theorem law_mapGrid : (f.mapGrid G).law = ENNReal.ofReal f.scale • G.law := rfl

@[simp] theorem id_mapGrid : (id L).mapGrid G = G :=
  Grid.ext _ _ (by simp) (fun _ => rfl)

@[simp] theorem comp_mapGrid (g : RankHom M N) :
    (g.comp f).mapGrid G = g.mapGrid (f.mapGrid G) := by
  refine Grid.ext _ _ ?_ (fun _ => rfl)
  rw [law_mapGrid, law_mapGrid, law_mapGrid, comp_scale, ENNReal.ofReal_mul g.scale_nonneg,
    mul_smul]

theorem mapGrid_map (φ : Ω → Θ) (hφ hm) :
    f.mapGrid (G.map φ hφ hm) = (f.mapGrid G).map φ hφ hm := by
  apply Grid.ext
  · simp [Measure.map_smul _ hφ.aemeasurable]
  · intro s hs
    simp [Grid.cut_map _ _ _ _ hs]

end RankHom

theorem Grid.Joint.mapGrid {G : Grid Ω L} {H : Grid Θ L} {K : Grid (Ω × Θ) L}
    (h : Joint G H K) : Joint (f.mapGrid G) (f.mapGrid H) (f.mapGrid K) where
  fst := by rw [← RankHom.mapGrid_map, h.fst]
  snd := by rw [← RankHom.mapGrid_map, h.snd]

variable [CutOK L] [CutOK M]

theorem Grid.Realizes.mapGrid {G : Grid Ω L} {F : Score L} {φ : Ω → ℝ}
    (h : G.Realizes F φ) : (f.mapGrid G).Realizes (f.mapScore F) φ :=
  ⟨h.meas, h.mono, fun t => congrArg f (h.cut_ge t)⟩

namespace RankHom

variable (F H : Score L)

theorem grid_mapScore : (f.mapScore F).grid = f.mapGrid F.grid :=
  ((f.mapScore F).grid_unique (F.realizes.mapGrid f)).symm

theorem pairGrid_mapScore :
    (f.mapScore F).pairGrid (f.mapScore H) = f.mapGrid (F.pairGrid H) :=
  ((f.mapScore F).pairGrid_unique _ ((F.realizes_fst H).mapGrid f)
    ((F.realizes_snd H).mapGrid f)).symm

@[simp] theorem law_mapScore : (f.mapScore F).law = ENNReal.ofReal f.scale • F.law :=
  congrArg Grid.law (f.grid_mapScore F)

@[simp] theorem pairLaw_mapScore :
    (f.mapScore F).pairLaw (f.mapScore H) = ENNReal.ofReal f.scale • F.pairLaw H := by
  rw [← Score.law_pairGrid, f.pairGrid_mapScore, f.law_mapGrid, Score.law_pairGrid]

@[simp] theorem mean_mapScore : (f.mapScore F).mean = f.scale * F.mean := by
  rw [Score.mean, Score.mean, law_mapScore, integral_smul_measure,
    ENNReal.toReal_ofReal f.scale_nonneg, smul_eq_mul]

@[simp] theorem pair_mapScore : (f.mapScore F).pair (f.mapScore H) = f.scale * F.pair H := by
  rw [Score.pair, Score.pair, pairLaw_mapScore, integral_smul_measure,
    ENNReal.toReal_ofReal f.scale_nonneg, smul_eq_mul]

@[simp] theorem d1_mapScore : (f.mapScore F).d1 (f.mapScore H) = f.scale * F.d1 H := by
  rw [Score.d1, Score.d1, pairLaw_mapScore, integral_smul_measure,
    ENNReal.toReal_ofReal f.scale_nonneg, smul_eq_mul]

@[simp] theorem d2_mapScore :
    (f.mapScore F).d2 (f.mapScore H) = Real.sqrt f.scale * F.d2 H := by
  rw [Score.d2, Score.d2, pairLaw_mapScore, integral_smul_measure,
    ENNReal.toReal_ofReal f.scale_nonneg, smul_eq_mul, Real.sqrt_mul f.scale_nonneg]

end RankHom

theorem Score.L1.mapScore {F : Score L} (h : F.L1) : (f.mapScore F).L1 := by
  rw [Score.L1, f.law_mapScore]
  exact Integrable.smul_measure h ENNReal.ofReal_ne_top

theorem Score.L2.mapScore {F : Score L} (h : F.L2) : (f.mapScore F).L2 := by
  rw [Score.L2, f.law_mapScore]
  exact Integrable.smul_measure h ENNReal.ofReal_ne_top

namespace RankHom

theorem l1_mapScore_iff (hp : 0 < f.scale) (F : Score L) : (f.mapScore F).L1 ↔ F.L1 := by
  rw [Score.L1, law_mapScore]
  exact integrable_smul_measure (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem l2_mapScore_iff (hp : 0 < f.scale) (F : Score L) : (f.mapScore F).L2 ↔ F.L2 := by
  rw [Score.L2, law_mapScore]
  exact integrable_smul_measure (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- Induced map on square-integrable scores. -/
def mapScore2 (F : Score2 L) : Score2 M :=
  ⟨f.mapScore F, F.l2.mapScore f⟩

@[simp] theorem toScore_mapScore2 (F : Score2 L) : (f.mapScore2 F).toScore = f.mapScore F := rfl

end OAI.NumberTheory.Langlands.RankHom
