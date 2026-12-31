module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.BinGrade

/-!
# Binary splittings for coefficient frames

A seam separates a subset of cells from the rest on a given element.
Separating collections of seams give full frame splits.

# Binary grading costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.CellFrame

open Set BlochKato.Section

variable {L : Type*} [CompleteLattice L] {ι : Type*}
variable (A : CellFrame L ι)

open Classical in
def binary (s : Set ι) : CellFrame L Bool :=
  A.push (fun i => decide (i ∈ s))

@[simp] lemma binary_true (s) : (A.binary s).cell true = A s := by
  classical
  change A {i | decide (i ∈ s) = true} = A s
  congr 1
  simp

@[simp] lemma binary_false (s) : (A.binary s).cell false = A sᶜ := by
  classical
  change A {i | decide (i ∈ s) = false} = A sᶜ
  congr 1
  ext
  simp

/-- Binary split. -/
def Seam (s : Set ι) (x : L) : Prop := (A.binary s).Framed x

variable {x y : L} {s : Set ι}

lemma seam_iff : A.Seam s x ↔ (x ⊓ A s) ⊔ (x ⊓ A sᶜ) = x := by
  rw [Seam, Framed, blend, iSup_bool_eq,binary_true,binary_false]

lemma seam_part (s t) : A.Seam s (A t) := by
  simp [seam_iff,← map_inf,← map_sup]

lemma seam_left (h : x ≤ A s) : A.Seam s x := by
  rw [seam_iff,inf_eq_left.mpr h, sup_eq_left.mpr inf_le_left]

lemma seam_right (h : x ≤ A sᶜ) : A.Seam s x := by
  rw [seam_iff,inf_eq_left.mpr h, sup_eq_right.mpr inf_le_left]

variable {A} [IsModularLattice L]

lemma Seam.inf (h : A.Seam s x) (k : A.Seam s y) : A.Seam s (x ⊓ y) :=
  Framed.inf h k

lemma Seam.sup (h : A.Seam s x) (k : A.Seam s y) : A.Seam s (x ⊔ y) :=
  Framed.sup h k

lemma Seam.bin (h : A.Seam s x) (t) : A.Seam s (BinGrade.op (A t) (A tᶜ) x) :=
  (h.inf (A.seam_part ..)).sup ((h.sup (A.seam_part ..)).inf (A.seam_part ..))

variable (A)

lemma seam_bin (s x) : A.Seam s (BinGrade.op (A s) (A sᶜ) x) :=
  (A.seam_left inf_le_right).sup (A.seam_right inf_le_right)

variable [Finite ι]

lemma framed_of_seams
    (sep : ∀ i j : ι, i ≠ j → ∃ s, A.Seam s x ∧ ¬ (i ∈ s ↔ j ∈ s)) :
    A.Framed x := by
  refine le_antisymm (A.blend_le.mpr fun _ => inf_le_left) ?_
  suffices ∀ t : Set ι, x ⊓ A t ≤ A.blend (fun _ => x) by simpa using this Set.univ
  intro t
  induction t using WellFounded.induction (wellFounded_lt (α := Set ι)) with
  | h t ih =>
    by_cases e : t.Subsingleton
    · rcases e.eq_empty_or_singleton with rfl|⟨i,rfl⟩
      · simp
      · exact A.at_le_blend (fun _ => x) i
    unfold Set.Subsingleton at e
    push Not at e
    obtain ⟨i,hi,j,hj,n⟩ := e
    obtain ⟨s,h,k⟩ := sep i j n
    rw [← A.seam_iff.mp (h.inf (A.seam_part s t))]
    simp_rw [inf_assoc, ← map_inf]
    refine sup_le (ih _ ⟨inf_le_left,fun c => k ?_⟩) (ih _ ⟨inf_le_left,fun c => k ?_⟩)
    · exact iff_of_true (c hi).2 (c hj).2
    · exact iff_of_false (c hi).2 (c hj).2

end OAI.NumberTheory.Langlands.CellFrame

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Set

/-- Separating list of subsets. -/
def Distinguishes {ι : Type*} (l : List (Set ι)) : Prop :=
  ∀ i j, i ≠ j → ∃ s ∈ l, ¬ (i ∈ s ↔ j ∈ s)

namespace Framer

variable {D : DivSys} {F : Fam D} {ι : Type} [Finite ι] (A : Framer F ι)

omit [Finite ι] in
lemma seam_bd {s x} (h : A.Seam s x) : A.Seam s (F.bd x) :=
  (A.binary s).framed_closure F.bd F.bd_inf F.bd_bot h

lemma seam_grade (s m) : A.Seam s (A.grade s m).val :=
  A.seam_bd (A.seam_bin ..)

/-- Batch grading, in reverse list order. -/
def batch (l : List (Set ι)) (m : F.Model) : F.Model :=
  l.foldr (fun s => A.grade s) m

@[simp] lemma batch_nil (m) : A.batch [] m = m := rfl
@[simp] lemma batch_cons (s l m) :
    A.batch (s::l) m = A.grade s (A.batch l m) := rfl

lemma seam_batch {s l} (h : s ∈ l) (m) : A.Seam s (A.batch l m).val := by
  induction l with
  | nil => cases h
  | cons t l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact A.seam_grade ..
    · exact A.seam_bd ((ih h).bin t)

/-- A separating batch fully splits. -/
lemma splits_batch {l} (h : Distinguishes l) (m) : A.Splits (A.batch l m) := by
  refine A.framed_of_seams fun i j n => ?_
  obtain ⟨s,hs,k⟩ := h i j n
  exact ⟨s,A.seam_batch hs m,k⟩

lemma batch_fixed (l) {m} (h : A.Splits m) : A.batch l m = m := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [batch_cons,ih,A.grade_fixed _ h]

end Framer

/-- Batch using all thresholds of a scalar function. -/
def thresholds {ι : Type*} [Fintype ι] (f : ι → ℝ) : List (Set ι) :=
  (Finset.univ.toList.map fun i => {j | f i ≤ f j})

lemma mem_thresholds {ι : Type*} [Fintype ι] {f : ι → ℝ} {s} :
    s ∈ thresholds f ↔ ∃ i, {j | f i ≤ f j} = s := by simp [thresholds]

lemma distinguishes_thresholds {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h : Function.Injective f) : Distinguishes (thresholds f) := by
  intro i j n
  rcases lt_or_gt_of_ne (h.ne n) with a|a
  · exact ⟨_,mem_thresholds.mpr ⟨j,rfl⟩,fun k => a.not_ge (k.mpr (by simp))⟩
  · exact ⟨_,mem_thresholds.mpr ⟨i,rfl⟩,fun k => a.not_ge (k.mp (by simp))⟩

end OAI.NumberTheory.Langlands.BlochKato.Section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open BinGrade Filter Topology
open scoped ENNReal

namespace BinGrade

variable {L : Type*} [CompleteLattice L] [IsModularLattice L] {P Q : L}
variable {x y : L}

lemma inf_op (x) : op P Q x ⊓ x = (x ⊓ P) ⊔ (x ⊓ Q) := by
  rw [op, sup_inf_assoc_of_le _ inf_le_left, inf_right_comm, inf_eq_right.mpr (le_sup_left (a := x) (b := P))]

lemma inf_low (d : IsCompl P Q) (x) :
    op P Q x ⊓ Q = (x ⊔ P) ⊓ Q := by
  rw [op, sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, d.inf_eq_bot]
  simp

lemma idempotent (d : IsCompl P Q) (x) : op P Q (op P Q x) = op P Q x := by
  rw [op, inf_high d, sup_high d]
  rfl

lemma loss (d : IsCompl P Q) (g : Gap L) (hy : op P Q y = y) (h : y ≤ x) :
    g x y = g x (op P Q x) + g (x ⊓ P) y + g (x ⊓ Q) y := by
  have yu : y ≤ op P Q x := hy ▸ mono _ _ h
  rw [add_assoc, g.split _ yu, inf_comm x (op ..), inf_op]
  congr 1
  -- join gap over y; diag
  let z := x ⊓ P ⊔ x ⊓ Q
  have yz : y ≤ z := by rw [show z = op P Q x ⊓ x from (inf_op x).symm]; exact le_inf yu h
  have sup (t : L) : (t ⊓ P ⊔ t ⊓ Q) ⊔ P = (t ⊓ Q) ⊔ P := by
    rw [sup_assoc, sup_eq_right.mpr (inf_le_right.trans le_sup_right)]
  have yp : y ⊔ P = (y ⊓ Q) ⊔ P :=
    calc
      _ = (y ⊓ P ⊔ y ⊓ Q) ⊔ P := by rw [← inf_op, hy, inf_idem]
      _ = _ := sup y
  rw [← g.diag_eq yz P, sup, sup_inf_assoc_of_le _ inf_le_right, inf_assoc,
    d.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq, g.inf_diag, add_comm]
  congr 1
  rw [g.sup_diag, ← g.trim_inf inf_le_right (y ⊔ P), yp,
    sup_inf_assoc_of_le _ inf_le_right, d.inf_eq_bot, sup_bot_eq, g.inf_diag]

end BinGrade

namespace Framer

open Fam

variable {D : DivSys} {F : Fam D} {ι : Type} [Finite ι] (A : Framer F ι)
variable (s t : Set ι) (i : Bool)
variable {m : F.Model} {d : D}

lemma beta_loss (h : F.line d ≤ m) :
    F.beta i m.val (F.line d).val =
      F.beta i m.val (A.grade s m).val +
      F.beta i (m.val ⊓ A s) (F.line d).val +
      F.beta i (m.val ⊓ A sᶜ) (F.line d).val := by
  rw [val_line, loss (A.parts s) _ (A.bin_here s _) h, val_grade,
    (F.beta i).congr_right (F.beta_bd i _) ((F.beta i).zero (F.le_bd _))]
  rfl

private lemma ignore_bd (x : F) (p y : F) :
    F.beta i (F.bd x ⊓ p) y = F.beta i (x ⊓ p) y :=
  (F.beta i).congr_left
    (nonpos_iff_eq_zero.mp (((F.beta i).inf_diag_le ..).trans (F.beta_bd ..).le))
    ((F.beta i).zero (inf_le_inf (F.le_bd _) le_rfl))

lemma beta_nest (h : F.line d ≤ m) (st : s ⊆ t ∨ t ⊆ s) :
    F.beta i ((A.grade s m).val ⊓ A t) (F.line d).val =
      F.beta i (m.val ⊓ A t) (F.line d).val := by
  let n := (F.line d).val
  have e (x) : A.bin s (x ⊓ A t) = A.bin s x ⊓ A t :=
    inf_mono (A.parts s) _ ((Or.symm st).imp (fun g => A.toCellFrame.mono g) (fun g => A.toCellFrame.mono g))
  have eq : F.beta i (A.bin s (m.val ⊓ A t)) (A.bin s (n ⊓ A t)) =
      F.beta i (m.val ⊓ A t) (n ⊓ A t) :=
    BinGrade.gap_eq (A.parts s) _ (inf_le_inf h le_rfl)
  have e' : A.bin s n = n := A.bin_here ..
  rw [e,e,e',Gap.inf_diag,Gap.inf_diag] at eq
  rwa [val_grade,ignore_bd]

lemma beta_increase (h : F.line d ≤ m) :
    F.beta i (m.val ⊓ A t) (F.line d).val ≤
      F.beta i ((A.grade s m).val ⊓ A t) (F.line d).val := by
  let n := (F.line d).val
  have k : A.bin s (n ⊓ A t) = n ⊓ A t :=
    A.bin_fixed _ (CellFrame.Framed.inf (A.splits_line d) (A.framed_part _))
  have w : A.bin s (m.val ⊓ A t) ≤ (A.grade s m).val ⊓ A t :=
    le_inf ((A.bin_mono s inf_le_left).trans (F.le_bd _))
      ((A.bin_mono s inf_le_right).trans (A.bin_fixed s (A.framed_part t)).le)
  have eq : F.beta i (A.bin s (m.val ⊓ A t)) (A.bin s (n ⊓ A t)) =
      F.beta i (m.val ⊓ A t) n := by
    exact (BinGrade.gap_eq (A.parts s) _ (inf_le_inf h le_rfl)).trans (Gap.inf_diag ..)
  rw [k,Gap.trim_inf _ (w.trans inf_le_right)] at eq
  exact eq.ge.trans ((F.beta i).mono_left w)

lemma beta_again :
    F.beta i (A.grade s m).val (A.grade s (A.grade s m)).val = 0 := by
  let x := A.bin s m.val
  rw [val_grade, val_grade, beta_bd_twice]
  exact (F.beta i).zero (le_trans (show x ≤ A.bin s x from (idempotent (A.parts s) _).ge)
    (A.bin_mono s (F.le_bd x)))

variable [F.Sound] [AxisAPI]

lemma grade_charges (m) : (A.grade s m).charges = m.charges := by
  funext k
  obtain ⟨d,-,m0,-⟩ := m.bounds
  have e := F.ax.charges_sub (A.grade_mono s m0) k
  rw [A.beta_grade_eq s k m0, A.grade_fixed s (A.splits_line _), ← F.ax.charges_sub m0] at e
  exact sub_left_injective e

lemma chi_grade (m) : m.chi ≤ (A.grade s m).chi := by
  refine le_of_tendsto_of_tendsto' (F.ax.chi_limit m) (F.ax.chi_limit _) fun w => ?_
  rw [F.ax.resid_all, F.ax.resid_all, grade_charges, EReal.coe_le_coe_iff]
  exact sub_le_sub_right (ENNReal.toReal_mono ((A.grade s m).small.finite ..).ne (A.ell_grade ..)) _

end Framer
end Section
end OAI.NumberTheory.Langlands.BlochKato
