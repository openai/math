module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.HubSpace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Print
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Matrix
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotOps
import OAI.NumberTheory.Langlands.GradeBasic

/-!
# Landing respects scalar matrices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Mirror ED
open scoped Space

variable {C : Ac.{0}} [Abel C] [Space C]

section
variable {X Y : C}

lemma lin_rel (r : RelA X Y) {ι : Type} (a : ι → K0) (x : ι → El X) (y : ι → El Y)
    (h : ∀ i, r (x i) (y i)) (s : Finset ι) :
    r (∑ i ∈ s, a i • x i) (∑ i ∈ s, a i • y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine r.add ?_ ih
    have k := Space.smul_mem (a i) (RelA.pair_mem_sb.mpr (h i))
    simpa [RelA.mem_sb] using k

variable {ι : Type} [Fintype ι] [LinearOrder ι]

lemma lin_gr (g : Grading X Y ι) (c d : Col) (M : Matrix d.pos c.pos K0) (u) :
    (c.lin d (Space.scalar Y) M).push ((c.grade g).grSub u) ≤
      (d.grade g).grSub ((c.lin d (Space.scalar X) M).push u) := by
  rw [Mor.push_le_iff,Grading.grSub_le]
  rintro i y ⟨x,h,k⟩
  rw [Col.cut_grade] at k
  refine (d.grade g).le_grSub _ i ⟨_,⟨x,h,rfl⟩, (Col.cut_grade ..).mpr fun j => ?_⟩
  rw [Col.lin,Pack.lin_eval,Col.lin,Pack.lin_eval]
  exact lin_rel _ _ _ _ k _

end

variable {I : Type} {U : UFrame I} [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D] [Space D]

lemma Pivot.map_lin {h : Hub U C D} (l : h.Linear)
    {X : I → C} {A : D} (p : Pivot h X A)
    (c d : Col) (M : Matrix d.pos c.pos K0) :
    (p.col c).map (p.col d) (fun i => c.lin d (Space.scalar (X i)) M) =
      c.lin d (Space.scalar A) M := by
  refine (c.pack A).ext_matrix (d.pack A) fun i j => ?_
  rw [Col.lin,Pack.inc_lin_proj, ← p.map_col_inc, ← p.map_col_proj,map_seq,map_seq]
  simp [Col.lin,p.map_scalar l]

open Var
variable {m : ModeAlg} {N : Ac.{0}} [Tensor N] {S : Stage m N C}
variable {x : I → C} {Λ : Type} {r : Negative S x Λ} {Z : D}

lemma Print.land_lin (p : Print U r Z) (h : p.hub.Linear)
    (w) (c d : Col) (M : Matrix d.pos c.pos K0) (u) :
    (c.lin d (Space.scalar _) M).push (p.land w c u) ≤
      p.land w d fun i => (c.lin d (Space.scalar _) M).push (u i) := by
  rw [← (p.pivot.word w).map_lin h,land,← Pivot.cut_push]
  exact OrderHomClass.mono ((p.pivot.word w).col d).limit
    (fun i => lin_gr _ c d M (u i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
