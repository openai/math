module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Score calls as means of positive parts
-/

public section
namespace OAI.NumberTheory.Langlands.Score

open Probability.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G : Score L}

theorem mean_sup_add_inf (hf : F.L1) (hg : G.L1) :
    (F ⊔ G).mean + (F ⊓ G).mean = F.mean + G.mean := by
  rw [← mean_add (hf.sup hg) (hf.inf hg), ← mean_add hf hg]
  have f := F.realizes_fst G
  have g := F.realizes_snd G
  exact congrArg mean (((f.sup g).add (f.inf g)).eq_of (f.add g) fun _ => max_add_min ..)

theorem callPayoff_eq (hf : F.L1) (a : ℝ) :
    callPayoff F.law a = (F ⊔ constant a).mean - rk (⊤ : L) * a := by
  rw [← F.diffLaw_zero, callPayoff_diffLaw hf bounded_zero.l2.l1,
    addConst_eq_add, zero_add, mean_constant]

theorem callPayoff_add_inf (hf : F.L1) (a : ℝ) :
    callPayoff F.law a + (F ⊓ constant a).mean = F.mean := by
  rw [callPayoff_eq hf]
  have h := mean_sup_add_inf hf (bounded_constant a).l2.l1
  rw [mean_constant] at h
  linarith

theorem callPayoff_low (hf : F.L1) {a} (ha : constant a ≤ F) :
    callPayoff F.law a = F.mean - rk (⊤ : L) * a := by
  rw [callPayoff_eq hf, sup_eq_left.mpr ha]

theorem callPayoff_high (hf : F.L1) {a} (ha : F ≤ constant a) :
    callPayoff F.law a = 0 := by
  rw [callPayoff_eq hf, sup_eq_right.mpr ha, mean_constant, sub_self]

theorem callPayoff_mono (hf : F.L1) (hg : G.L1) (h : F ≤ G) (a : ℝ) :
    callPayoff F.law a ≤ callPayoff G.law a := by
  have k := (bounded_constant (L := L) a).l2.l1
  rw [callPayoff_eq hf,callPayoff_eq hg]
  exact sub_le_sub (mean_monotone (hf.sup k) (hg.sup k) (sup_le_sup h le_rfl)) le_rfl

theorem callPayoff_sub_le (hf : F.L1) (hg : G.L1) (h : F ≤ G) (a : ℝ) :
    callPayoff G.law a - callPayoff F.law a ≤ G.mean - F.mean := by
  have k := (bounded_constant (L := L) a).l2.l1
  linarith [mean_monotone (hf.inf k) (hg.inf k) (inf_le_inf h le_rfl),
    callPayoff_add_inf hf a,callPayoff_add_inf hg a]

theorem inf_const_subadd (hf : 0 ≤ F) (hg : 0 ≤ G) {a} (ha : 0 ≤ a) :
    (F + G) ⊓ constant a ≤ (F ⊓ constant a) + (G ⊓ constant a) := by
  have f := F.realizes_fst G
  have g := F.realizes_snd G
  have k := (F.pairGrid G).realizes_constant a
  have z := (F.pairGrid G).realizes_constant 0
  apply (((f.add g).inf k).le_iff ((f.inf k).add (g.inf k))).mpr
  filter_upwards [(z.le_iff f).mp hf,(z.le_iff g).mp hg] with p hp hq
  grind

theorem callPayoff_superadd (hf : F.L1) (hg : G.L1) (nf : 0 ≤ F) (ng : 0 ≤ G)
    {a} (ha : 0 ≤ a) :
    callPayoff F.law a + callPayoff G.law a ≤ callPayoff (F+G).law a := by
  have k := (bounded_constant (L := L) a).l2.l1
  have h := mean_monotone ((hf.add hg).inf k) ((hf.inf k).add (hg.inf k)) (inf_const_subadd nf ng ha)
  rw [mean_add (hf.inf k) (hg.inf k)] at h
  linarith [callPayoff_add_inf hf a,callPayoff_add_inf hg a,mean_add hf hg,
    callPayoff_add_inf (hf.add hg) a]

end OAI.NumberTheory.Langlands.Score
