module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Panes
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.NumberTheory.Langlands.Lab.Pack
public import OAI.NumberTheory.Langlands.Pivot

/-!
# Packing rectangular patches

Pivoting one register off the pack. Rectangular formula for
intersection of reduction cylinders; also reduction of sums for these
cylinders.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bays

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {X Y Z : FB C} {H : ℝ}

open Lab
variable {K : LabelKit} {ι : Type} [inst : Fintype ι]
  (R : KitRep K (FB C)) (A : ι → Lab K)

abbrev hall {ι : Type} [Finite ι] (R : KitRep K (FB C)) (A : ι → Lab K) := R.wire (pack A)
abbrev PartsCut := ∀ i, Strip (R.wire (A i))

def mat (s : PartsCut R A) : Strip (hall R A) :=
  R.fiber.sub.weave (.pack A) s


open Classical in
def clip (i : ι) (s : Strip (R.wire (A i))) : PartsCut R A :=
  Function.update ⊤ i s

def cyl (i : ι) (s : Strip (R.wire (A i))) :=
  mat R A (clip R A i s)

def curtain (k : PartsCut R A) :=
  Finset.univ.sup fun i => cyl R A i (k i)

lemma mat_top : mat R A ⊤ = ⊤ := R.fiber.sub_top _

lemma mat_empty [IsEmpty ι] (s : PartsCut R A) : mat R A s = ⊤ := by
  rw [← mat_top R A, Subsingleton.elim s ⊤]

abbrev wing (i : ι) (j : PivotTail i) := A j

def hatch (i : ι) :
    Gate (pack A) ((A i).prod (pack (wing A i))) :=
  ((Lab.Parts.pack A).exists_pivot_gate i (.pack _)).choose

lemma pivot (i : ι) :
    (Lab.Parts.pack A).Pivot i (.pack _) (hatch A i) :=
  ((Lab.Parts.pack A).exists_pivot_gate i (.pack _)).choose_spec

def sash (i : ι) : Sash (R.wire (A i)) (hall R (wing A i)) (hall R A) :=
  (R.tensIso ..).trans (R.gate (hatch A i).symm)

lemma box (i : ι) (s : Strip (R.wire (A i))) (t : Strip (hall R (wing A i))) :
    (sash R A i).box s t =
      R.fiber.sub.act (hatch A i).symm (R.fiber.sub.mul s t) := by
  rw [KitRep.sub_act, KitRep.sub_mul, KitRep.fiber_tensIso]
  change ((gen C).map (_ ≫ₐ _)).push _ = _
  rw [AF.map_seq,Mor.seq_push]
  rfl


lemma clip_self (i : ι) (s : Strip (R.wire (A i))) : clip R A i s i = s := by
  classical exact Function.update_self ..

lemma clip_ne {i j : ι} (s : Strip (R.wire (A i))) (h : j ≠ i) :
    clip R A i s j = ⊤ := by classical exact Function.update_of_ne h _ _

section Tail

variable [DecidableEq ι]

lemma mat_peel (s : PartsCut R A) (i : ι) :
    mat R A s =
      (sash R A i).box (s i) (mat R (wing A i) fun j => s j) := by
  have h := pivot A i
  rw [box, mat, mat,
    ← Weaver.tile_id_eq (G := R.fiber.sub),
    Weaver.tile_act, Weaver.tile_mulPayload, Weaver.tile_weave, Weaver.tile_weave,
    Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [Gate.symm_symm, id_eq, h.fst, h.tail]

lemma cyl_tail (i : ι) (j : PivotTail i) (s : Strip (R.wire (A j))) :
    cyl R A j s = (sash R A i).box ⊤ (cyl R (wing A i) j s) := by
  have h : clip R A j s i = ⊤ := clip_ne R A s j.prop.symm
  rw [cyl, mat_peel _ _ _ i, h, cyl]
  congr 2
  funext k
  by_cases e : k = j
  · subst k
    rw [clip_self,clip_self]
  rw [clip_ne (h := fun h => e (Subtype.ext h)), clip_ne (h := e)]

end Tail

lemma cyl_head (i : ι) (s : Strip (R.wire (A i))) :
    cyl R A i s = (sash R A i).box s ⊤ := by
  classical
  have e : (fun j : PivotTail i => clip R A i s j) = ⊤ :=
    funext fun j => Function.update_of_ne j.prop _ _
  rw [cyl,mat_peel _ _ _ i,e,mat_top,clip,Function.update_self]

lemma cyl_top (i : ι) : cyl R A i ⊤ = ⊤ := by rw [cyl_head,Sash.box_top]

lemma cyl_bot (i : ι) : cyl R A i ⊥ = ⊥ := by rw [cyl_head,Sash.bot_box]

lemma curtain_empty [IsEmpty ι] (k : PartsCut R A) : curtain R A k = ⊥ := by simp [curtain]

lemma curtain_bot : curtain R A ⊥ = ⊥ :=
  le_bot_iff.mp (Finset.sup_le fun i _ => (cyl_bot R A i).le)

lemma curtain_peel [DecidableEq ι] (k : PartsCut R A) (i : ι) :
    curtain R A k = (sash R A i).blind (k i)
      (curtain R (wing A i) fun j => k j) := by
  rw [Sash.blind,← cyl_head,curtain,curtain,Sash.box_fin]
  simp_rw [← cyl_tail]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases e : j = i
    · rw [e]; exact le_sup_left
    exact le_sup_of_le_right (Finset.le_sup (f := fun j : PivotTail i => cyl R A j (k j))
      (Finset.mem_univ ⟨j,e⟩))
  · have h j := Finset.le_sup (f := fun j => cyl R A j (k j)) (Finset.mem_univ j)
    exact sup_le (h i) (Finset.sup_le fun j _ => h j)

lemma red_mat (s : PartsCut R A) (H : ℝ) :
    genRed H (mat R A s) = Finset.univ.inf (fun i => genRed H (cyl R A i (s i))) := by
  classical
  let f (I : Finset ι) (i : ι) := if i ∈ I then s i else ⊤
  suffices ∀ I : Finset ι, genRed H (mat R A (f I)) =
      I.inf (fun i => genRed H (cyl R A i (s i))) by
    rw [← this, show f Finset.univ = s by funext; simp [f]]
  intro I
  induction I using Finset.cons_induction with
  | empty => rw [Finset.inf_empty,show f ∅ = ⊤ by ext; simp [f],mat_top,genRed_top]
  | cons i I hi ih =>
    have aux : (fun j : PivotTail i => f (I.cons i hi) j) = fun j : PivotTail i => f I j := by
      funext j
      simp [f, j.prop]
    rw [Finset.inf_cons,← ih,mat_peel _ _ _ i,cyl_head,
      mat_peel _ _ (f I) i,aux,show f I i = ⊤ by simp [f,hi],
      show f (I.cons i hi) i = s i by simp [f],← Sash.inf_pair]

lemma red_curtain (k : PartsCut R A) (H : ℝ) :
    genRed H (curtain R A k) =
      Finset.univ.sup (fun i => genRed H (cyl R A i (k i))) := by
  classical
  let f (I : Finset ι) (i : ι) := if i ∈ I then k i else ⊥
  suffices ∀ I : Finset ι, genRed H (curtain R A (f I)) =
      I.sup (fun i => genRed H (cyl R A i (k i))) by
    rw [← this, show f Finset.univ = k by funext; simp [f]]
  intro I
  induction I using Finset.cons_induction with
  | empty => rw [Finset.sup_empty,show f ∅ = ⊥ by ext; simp [f],curtain_bot,genRed_bot]
  | cons i I hi ih =>
    have aux : (fun j : PivotTail i => f (I.cons i hi) j) = fun j : PivotTail i => f I j := by
      funext j
      simp [f, j.prop]
    rw [Finset.sup_cons,← ih,curtain_peel _ _ _ i,cyl_head,
      curtain_peel _ _ (f I) i,aux,show f I i = ⊥ by simp [f,hi],
      show f (I.cons i hi) i = k i by simp [f],Sash.bot_blind,Sash.blind,Sash.sup_pair]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bays
