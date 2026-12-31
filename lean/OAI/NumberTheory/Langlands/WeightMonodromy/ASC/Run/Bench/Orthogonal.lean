module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Heat
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Optics
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Heating channels and measurements
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench

open GaloisReciprocity

section

variable {S : Static} {B C : Alphabet} {U V W : S.Flag B}

theorem apart_run (p : Port B C) (h : ApartShown₂ (S := S) U V W) :
    ApartShown₂ (S := S) (S.run p U) (S.run p V) (S.run p W) := by
  obtain ⟨_, _, _, _, h, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩ := h
  simp only [← Rack.run_trans]
  exact ⟨_, _, _, _, h.post p, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩

theorem apart_trim (r : ℝ) (h : ApartShown₂ (S := S) U V W) :
    ApartShown₂ (S := S) (trim r U) V W := by
  obtain ⟨_, _, _, _, h, ⟨_, rfl⟩, rest⟩ := h
  rw [← run_trim]
  exact ⟨_, _, _, _, h, ⟨_, rfl⟩, rest⟩

end

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}
variable (j : Bench k E q)

variable [Fintype K.G] {U : (F.slot j.X).Flag P.full} (hu : U = j.keep ∨ U = j.keep')
include hu

/-- On each column the heaters occupy an independent port from certain
centered static tests. Their age component is bare (single-letter)
so may be played on the port too. This property is beam-stable. -/
theorem column_zero (g : K.G) {Z : Screen S} (b : Beam (F.slot (j.L.col .high g)) Z)
    (test : S.Flag P.full) (mean : test.mean = 0)
    (apart : ApartShown₂ (S := S) test (S.run P.corePort (P.k g)) (S.run P.corePort P.k')) :
    (b.flag ((j.panel g).flag (trim k.R U))).pair (Z.play test) = 0 := by
  let Y := F.slot (j.L.col .high g)
  obtain ⟨_, _, p, a, hp, ⟨_, rfl⟩, ⟨v, ev⟩, w, ew⟩ := apart
  have dyn : (j.panel g).flag U ∈ Set.range (Y.run a) := by
    rcases hu with rfl | rfl
    · refine ⟨Y.play v + F.age _, ?_⟩
      rw [panel_keep, Rack.run_add, Rack.run_add, ← Screen.play_run, ← Screen.play_run,
        ev, j.h.slot.run_age, j.h.slot.run_age]
    · refine ⟨Y.play w, ?_⟩
      rw [panel_keep', ← Screen.play_run, ← Screen.play_run, ew]
  obtain ⟨d, ed⟩ := dyn
  rw [Rack.mean_run] at mean
  rw [flag_trim, ← ed, ← run_trim, Beam.flag_run, pair_ports hp.symm, mean, mul_zero]

public theorem keep_target : (trim k.R U).pair j.target = 0 := by
  rw [(panels j.h.slot j.L .high).pair_eq]
  refine Finset.sum_eq_zero fun g _ => ?_
  apply mul_eq_zero_of_right
  rw [target, Beam.flag_run, j.L.flag_display _ _ j.h.slot, ← Screen.play_run,
    ← Beam.flag_id ((F.res _).flag _)]
  exact j.column_zero hu _ _ _ (by rw [Rack.mean_run, (j.h.trial.sound.env_x g).mean])
    (apart_run _ (j.h.trial.sound.x_k g))

public theorem keep_probe (i : I) :
    0 ≤ ((j.left i).flag (trim k.R U)).pair (j.probe i) := by
  rw [(j.panes i).pair_eq]
  refine Finset.sum_nonneg ?_
  rintro ⟨g,l⟩ -
  apply mul_nonneg ((j.panes i).nonneg (g,l))
  rw [focus_probe, focus_left, Score.pair_comm, Score2.toScore_add]
  apply le_trans _ (Score.pair_add_le (Score2.l2 _) (Score2.l2 _) (Score2.l2 _))
  rw [ramp_right j.h.slot j.h.lens (j.pane_on ..) j.h.r.le, add_zero, Score.pair_comm]
  exact le_of_eq (j.column_zero hu _ _ _ ((j.h.trial.sound.env_y i l).mean_trim _ j.h.r.le)
    (apart_trim _ (j.h.trial.sound.y_k i l g))).symm

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
