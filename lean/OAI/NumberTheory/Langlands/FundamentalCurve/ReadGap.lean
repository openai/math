module

public import OAI.NumberTheory.Langlands.PointReading
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-!
# Directed gaps from readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Abel D] {X Y : C}

/-- Rank of image. -/
def rkSub (a : C → ℝ) (U : Sb X) : ℝ := rkArrow a U.incl

/-- Directed gap of images. -/
def readGap (a : C → ℝ) (U V : Sb X) : ℝ := rkSub a (U ⊔ V) - rkSub a V

variable {F : AF C D}

theorem rkSub_read (l : Length D ℝ) (hF : F.RightExact) (U : Sb X) :
    rkSub (fun X => l (F X)) U = l.sb (F.sub U) :=
  rkArrow_read l hF _

theorem gap_read (l : Length D ℝ) (hF : F.RightExact) (U V : Sb X) :
    readGap (fun X => l (F X)) U V =
      l.sb (F.sub U ⊔ F.sub V) - l.sb (F.sub V) := by
  simp only [readGap, rkSub_read l hF,hF.sub_sup]

theorem IsReading.rkSub_precomp {b : D → ℝ} (h : IsReading b)
    (hF : F.RightExact) (U : Sb X) :
    rkSub (fun X => b (F X)) U = rkSub b (F.sub U) :=
  (h.rk_precomp hF _).trans (h.rk_range _).symm

theorem IsReading.gap_precomp {b : D → ℝ} (h : IsReading b)
    (hF : F.RightExact) (U V : Sb X) :
    readGap (fun X => b (F X)) U V = readGap b (F.sub U) (F.sub V) := by
  simp only [readGap,h.rkSub_precomp hF,hF.sub_sup]

namespace IsReading

variable {a : C → ℝ} (h : IsReading a)

include h

theorem rkSub_mono : Monotone (rkSub a (X := X)) := by
  obtain ⟨_,_,F,l,hF,rfl⟩ := h
  intro U V e
  rw [rkSub_read l hF, rkSub_read l hF]
  exact l.sb_mono (F.sub_mono e)

theorem rkSub_eq (U : Sb X) : rkSub a U = a X - a U.quot := h.rk_incl U

theorem gap_eq (U V : Sb X) : readGap a U V = a V.quot - a (U ⊔ V).quot := by
  rw [readGap, h.rkSub_eq,h.rkSub_eq, sub_sub_sub_cancel_left]

theorem gap_nonneg (U V : Sb X) : 0 ≤ readGap a U V :=
  sub_nonneg.mpr (h.rkSub_mono le_sup_right)

theorem gap_triangle (U V W : Sb X) :
    readGap a U W ≤ readGap a U V + readGap a V W := by
  obtain ⟨_,_,F,l,hF,rfl⟩ := h
  simp only [gap_read l hF]
  generalize F.sub U = u, F.sub V = v, F.sub W = w
  linarith only [l.modular (u ⊔ v) (v ⊔ w),
    l.sb_mono (show u ⊔ w ≤ (u ⊔ v) ⊔ (v ⊔ w) from sup_le_sup le_sup_left le_sup_right),
    l.sb_mono (show v ≤ (u ⊔ v) ⊓ (v ⊔ w) from le_inf le_sup_right le_sup_left)]

theorem gap_push_rk (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    readGap a (f.push U) V = rkArrow a (U.incl ≫ₐ f ≫ₐ V.proj) := by
  obtain ⟨_,_,F,l,hF,rfl⟩ := h
  rw [gap_read l hF,hF.sub_push, rkArrow_read l hF,F.map_seq,F.map_seq]
  have ker : F.sub V = (F.map V.proj).ker :=
    (hF V.short.exact V.proj_epic).1.range
  rw [ker,Length.rk, Mor.range_seq, Mor.seq_push]
  set W := (F.map f).push (F.sub U)
  set p := F.map V.proj
  change _ = l.sb (p.push W)
  linarith only [l.modular W p.ker,l.sb_push_add p W]

theorem gap_rk (U V : Sb X) :
    readGap a U V = rkArrow a (U.incl ≫ₐ V.proj) := by
  simpa using h.gap_push_rk (aid X) U V

theorem gap_push (f : Mor X Y) (U V : Sb X) :
    readGap a (f.push U) (f.push V) ≤ readGap a U V := by
  rw [h.gap_push_rk, h.gap_rk]
  obtain ⟨φ,hφ⟩ := V.proj_epic.exists_desc (f ≫ₐ (f.push V).proj)
    (by rw [Sb.ker_proj, Mor.ker_seq,Sb.ker_proj]; exact Mor.push_le_iff.mp le_rfl)
  rw [← hφ, ← Mor.seq_assoc]
  exact h.rk_seq_le_left ..

theorem gap_iso (i : IsoA X Y) (U V : Sb X) :
    readGap a (i.hom.push U) (i.hom.push V) = readGap a U V := by
  refine le_antisymm (h.gap_push ..) ?_
  simpa [← Mor.seq_push] using h.gap_push i.inv (i.hom.push U) (i.hom.push V)

end IsReading

theorem readGap_of_le (a : C → ℝ) {U V : Sb X} (h : U ≤ V) : readGap a U V = 0 := by
  rw [readGap,sup_eq_right.mpr h,sub_self]

theorem readGap_of_ge (a : C → ℝ) {U V : Sb X} (h : U ≤ V) :
    readGap a V U = rkSub a V - rkSub a U := by
  rw [readGap,sup_eq_left.mpr h]

end OAI.NumberTheory.Langlands.FundamentalCurve
