module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Year-local defect cost calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Lamp

open scoped Ac
variable {B : Bench} (p : Lamp B) {X Y : p.C}

def gap (U V : Sb X) := p.ν (U.defect V)

theorem ν_sb_mono {U V : Sb X} (h : U ≤ V) : p.ν U.obj ≤ p.ν V.obj :=
  p.ν_monic (Sb.ofLE_monic h)

theorem ν_range (f : Mor X Y) :
    p.ν f.range.obj = p.ν f.ker.quot :=
  (p.ν_iso f.quotKerIsoRange).symm

theorem ν_top_sb (X : p.C) : p.ν (⊤ : Sb X).obj = p.ν X :=
  le_antisymm (p.ν_monic (Sb.incl_monic _)) (p.ν_epic (Mor.epic_iff_range.mpr (Sb.range_incl _)))

theorem gap_def (U V : Sb X) : p.gap U V = p.ν (V.proj.push U).obj := rfl

theorem gap_nonneg (U V : Sb X) : 0 ≤ p.gap U V := p.ν_nonneg _

theorem gap_mono {U U' : Sb X} (h : U ≤ U') (V : Sb X) :
    p.gap U V ≤ p.gap U' V :=
  p.ν_sb_mono (V.proj.push_mono h)

theorem gap_right (U V : Sb X) :
    p.gap U V = p.ν (U.incl.pull V).quot := by
  have h := p.ν_range (U.incl ≫ₐ V.proj)
  rw [Mor.range_seq,U.range_incl,Mor.ker_seq,V.ker_proj] at h
  exact h

theorem gap_anti (U : Sb X) {V V' : Sb X} (h : V ≤ V') :
    p.gap U V' ≤ p.gap U V := by
  rw [gap_right,gap_right]
  exact p.ν_epic (Sb.quotOfLE_epic (U.incl.pull_mono h))

theorem gap_top (V : Sb X) : p.gap ⊤ V = p.ν V.quot := by
  rw [gap_def,Mor.push_top,V.proj_epic.range,ν_top_sb]

theorem gap_gc (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    p.gap (f.push U) V = p.gap U (f.pull V) := by
  have h := p.ν_range (U.incl ≫ₐ f ≫ₐ V.proj)
  rw [Mor.range_seq,U.range_incl,Mor.seq_push,Mor.ker_seq,Mor.ker_seq,V.ker_proj] at h
  rw [gap_def,h,← gap_right]

theorem gap_inf (U V : Sb X) :
    p.gap U (U ⊓ V) = p.gap U V := by
  have t : U.incl.pull U = ⊤ := by
    apply top_unique
    rw [← Mor.push_le_iff,Mor.push_top,U.range_incl]
  rw [gap_right,gap_right,Mor.pull_inf,t,top_inf_eq]

theorem gap_push (f : Mor X Y) (U V : Sb X) :
    p.gap (f.push U) (f.push V) ≤ p.gap U V := by
  rw [gap_gc]
  exact p.gap_anti U (Mor.push_le_iff.mp le_rfl)

theorem gap_push_monic {f : Mor X Y} (h : f.Monic) (U V : Sb X) :
    p.gap (f.push U) (f.push V) = p.gap U V := by
  rw [gap_gc,h.pull_push]

theorem gap_pull (f : Mor X Y) (U V : Sb Y) :
    p.gap (f.pull U) (f.pull V) ≤ p.gap U V := by
  rw [← gap_gc]
  exact p.gap_mono (Mor.push_le_iff.mpr le_rfl) _

theorem gap_quote (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    p.gap U (U ⊓ f.pull V) = p.gap (f.push U) V := by
  rw [gap_inf,gap_gc]

theorem ν_le_gap (U V : Sb X) :
    p.ν U.obj ≤ p.ν V.obj + p.gap U V := by
  rw [gap_right]
  let T := U.incl.pull V
  refine (p.ν_exact T.short.exact).trans (add_le_add_left ?_ _)
  have t : (T.incl ≫ₐ U.incl).range ≤ V := by
    rw [Mor.range_seq,T.range_incl,Mor.push_le_iff]
  apply p.ν_monic (f := V.lift _ t)
  apply Mor.Monic.of_seq (g := V.incl)
  rw [Sb.lift_incl]
  exact T.incl_monic.seq U.incl_monic

theorem gap_triangle (U V W : Sb X) :
    p.gap U W ≤ p.gap U V + p.gap V W := by
  rw [gap_def,gap_def _ V,add_comm]
  exact (p.ν_le_gap ..).trans (add_le_add le_rfl (p.gap_push ..))

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
