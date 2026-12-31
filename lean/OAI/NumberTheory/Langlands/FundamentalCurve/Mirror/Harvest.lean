module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tray
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grade
public import OAI.NumberTheory.Langlands.GradeRank

/-! Marked coordinates of a graded sample. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Tray
open scoped Ac

set_option autoImplicit false

variable {κ J K : Type} [Fintype κ] [LinearOrder κ] [Fintype J] [Fintype K]
variable {C : Ac.{0}} [Abel C] {X Y : C}

namespace Harvest

variable (g : Grading X Y κ)

abbrev grade (J : Type) [Fintype J] := (Col.num J).grade g

lemma cut (k x y) : (grade g J).cut k x y ↔ ∀ j, g.cut k (row X j x) (row Y j y) :=
  ((Col.num J).cut_grade g k x y).trans (Col.positions J).surjective.forall

lemma maps_row (j : J) : (grade g J).Maps g (row X j) (row Y j) :=
  fun _ _ _ h => (cut ..).mp h _

lemma maps_sel (m : K → J) : (grade g J).Maps (grade g K) (sel X m) (sel Y m) :=
  fun _ _ _ h => (cut ..).mpr (fun _ => by rw [row_sel,row_sel]; exact (cut ..).mp h _)

lemma block (k) :
    (grade g J).split.block k = (parallel J (g.split.block k).incl).range := by
  ext y
  rw [mem_par]
  simp only [Sb.range_incl,Split.block,Split.mem_part]
  have h (j : J) := (maps_row g j).blockwise.apply {k} y
  simp_rw [←h]
  exact ⟨fun e j => congrArg _ e, Tray.ext⟩


variable [Measured C] (u : Sb (cols J X)) (k : κ)

/-- Harvest of one grade. -/
def gain (m : K → J) := rk ((sel Y m).push (((grade g J).cut k).push u))

lemma gain_le (m : K → J) :
    gain g u k m ≤ rk (((grade g J).cut k).push u) :=
  (len C).sb_push_le ..

lemma gain_cap (m : K → J) :
    gain g u k m ≤ Fintype.card K * rk (g.split.block k) := by
  have le : (sel Y m).push (((grade g J).cut k).push u) ≤ (grade g K).split.block k := by
    rintro _ ⟨x,hx,rfl⟩
    exact (maps_sel g m).blockwise.block k ((grade g J).push_le_block k u hx)
  rw [block] at le
  refine (rk_mono le).trans ?_
  exact ((len C).rk_le_src _).trans Tray.length.le

end Harvest

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
