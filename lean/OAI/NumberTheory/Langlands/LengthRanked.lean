module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Rank metric on subobjects

For a measured abelian category, subobjects form ranked lattices. Images and preimages are
adjoint even for the directed gaps. Length-completeness implies order and metric completeness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y : C}

namespace Sb

instance : Ranked (Sb X) where
  rk := (len C).sb
  rk_strictMono := (len_faithful C).sb_strictMono X
  rk_sup_add_rk_inf := (len C).modular

instance : MetricSpace (Sb X) := Ranked.metricSpace _

theorem rk_eq (S : Sb X) : rk S = (len C).sb S := rfl

@[simp] theorem rk_top (X : C) : rk (⊤ : Sb X) = len C X :=
  (len C).sb_top X

theorem rk_bot (X : C) : rk (⊥ : Sb X) = 0 := (len C).sb_bot X

theorem dist_eq (S T : Sb X) : dist S T = (len C).sbDist S T :=
  rdist_eq S T

theorem gap_eq_rk (S T : Sb X) : gap S T = (len C).rk (S.incl ≫ₐ T.proj) := by
  rw [gap, rk_eq, rk_eq, sub_eq_iff_eq_add, Length.rk_incl_seq]
  simpa only [ker_proj] using ((len C).sb_push_add T.proj S).symm

end Sb

namespace Mor

variable (f : Mor X Y)

theorem gap_push_eq_rk (S : Sb X) (T : Sb Y) :
    gap (f.push S) T = (len C).rk (S.incl ≫ₐ f ≫ₐ T.proj) := by
  rw [Sb.gap_eq_rk, Length.rk_incl_seq, Length.rk_incl_seq, seq_push]

theorem gap_gc (S : Sb X) (T : Sb Y) :
    gap (f.push S) T = gap S (f.pull T) := by
  rw [gap_push_eq_rk, Sb.gap_eq_rk, Length.rk_eq_quot_ker, Length.rk_eq_quot_ker]
  simp only [ker_seq, Sb.ker_proj]

theorem gap_push (S T : Sb X) :
    gap (f.push S) (f.push T) ≤ gap S T := by
  rw [gap_gc]; exact gap_anti_right (push_le_iff.mp le_rfl) S

theorem gap_pull (S T : Sb Y) :
    gap (f.pull S) (f.pull T) ≤ gap S T := by
  rw [← gap_gc]; exact gap_mono_left (push_le_iff.mpr le_rfl) T

theorem dist_push_le (S T : Sb X) :
    dist (f.push S) (f.push T) ≤ dist S T :=
  add_le_add (f.gap_push ..) (f.gap_push ..)

theorem dist_pull_le (S T : Sb Y) :
    dist (f.pull S) (f.pull T) ≤ dist S T :=
  add_le_add (f.gap_pull ..) (f.gap_pull ..)

theorem lipschitzWith_push : LipschitzWith 1 f.push :=
  LipschitzWith.of_dist_le_mul (by simpa using f.dist_push_le)

theorem lipschitzWith_pull : LipschitzWith 1 f.pull :=
  LipschitzWith.of_dist_le_mul (by simpa using f.dist_pull_le)

theorem continuous_push : Continuous f.push := f.lipschitzWith_push.continuous

theorem continuous_pull : Continuous f.pull := f.lipschitzWith_pull.continuous

end Mor

theorem lengthComplete_iff :
    LengthComplete C ↔ ∀ X : C, CompleteSpace (Sb X) := by
  simp only [show LengthComplete C ↔ (len C).Complete from
    ⟨fun h => h.complete, fun h => ⟨h⟩⟩, Length.Complete, ← Sb.dist_eq,
    ← Metric.cauchySeq_iff, ← Metric.tendsto_atTop]
  exact ⟨fun h X => Metric.complete_of_cauchySeq_tendsto (h X),
    fun _ _ _ => cauchySeq_tendsto_of_complete⟩

variable [LengthComplete C]

instance : CompleteSpace (Sb X) := lengthComplete_iff.mp inferInstance X

instance : RankCC (Sb X) := RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice (Sb X) := Ranked.completeLattice _

instance : CutOK (Sb X) where
  rk_bot := Sb.rk_bot X

end OAI.NumberTheory.Langlands
