module

public import OAI.NumberTheory.Langlands.OC.Persistent
public import OAI.NumberTheory.Langlands.OC.Stages
import OAI.NumberTheory.Langlands.OC.Mat.BudgetMap
import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
# Exhausting by single-field data
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {s : Scale} {R : Arith} {F E K : LField}

namespace Data

structure Compatible (d : Data s R) (h : F ≤ E) : Prop where
  pull (m) : d.twist (Divisor.pull m h) = d.twist m
  incl {A B M} (hm : Mat.Admissible M) :
    d.map A B (M.map (LField.incl h)) = d.map A B M

theorem Stage.incl_of {d : Data s R} {X Y A B} (x : d.Stage X A) (y : d.Stage Y B)
    {le : F ≤ E} (h : d.Compatible le) {M : Mat X Y F} (hm : M.Admissible) :
    x.map y (M.map (LField.incl le)) = x.map y M := by
  cases x; cases y; exact h.incl hm

open Classical in
@[expose, instance_reducible] def below (d : Data s R) (K : LField) : Data s R where
  atom := d.atom
  map {F} A B M :=
    if h : F ≤ K then d.map A B (M.map (LField.incl h)) else d.map A B M
  twist {F} m :=
    if h : F ≤ K then d.twist (m.pull h) else d.twist m

variable {d : Data s R}

theorem below_twist (le : F ≤ K) (m) :
    (d.below K).twist m = d.twist (m.pull le) :=
  dite_eq_left le

theorem below_map (le : F ≤ K) (A B M) :
    (d.below K).map A B M = d.map A B (M.map (LField.incl le)) :=
  dite_eq_left le

theorem below_good (h : d.Good K) (le : F ≤ K) : (d.below K).Good F where
  neutral := h.neutral
  rank_reg := h.rank_reg
  twistLaw :=
    { add := by
        intros
        simp only [below_twist le, Divisor.pull, Divisor.map_add', h.twistLaw.add]
      mono := fun _ _ e => by
        rw [below_twist le, below_twist le]
        exact h.twistLaw.mono ((Divisor.map_le_map _).mpr e)
      deg := by intro; simp only [below_twist le, h.twistLaw.deg, Divisor.pull, Divisor.deg_map]
      sup := by
        intros
        simp only [below_twist le, Divisor.pull, Divisor.map_sup']
        exact h.twistLaw.sup .. }
  budget hm := by rw [below_twist le, below_map le]; exact h.budget (hm.map _)
  congr hm e := by
    rw [below_map le, below_map le]
    apply h.congr (hm.map _)
    exact e.mono fun _ hi => by rw [Mat.map_apply, Mat.map_apply, hi]
  id _ := by rw [below_map le, Mat.map_id]; exact h.id _
  add hm hn := by
    simp only [below_map le, Mat.map_add]
    exact h.add (hm.map _) (hn.map _)
  seq hm hn := by
    simp only [below_map le, Mat.map_seq]
    exact h.seq (hm.map _) (hn.map _)
  tensor hm hn := by
    simp only [below_map le, Mat.map_tensor]
    exact h.tensor (hm.map _) (hn.map _)
  braid A B := by rw [below_map le, Mat.braid, Mat.map_ofFn]; exact h.braid A B
  assoc A B C := by rw [below_map le, Mat.assoc, Mat.map_ofFn]; exact h.assoc A B C
  lUnit A := by rw [below_map le, Mat.lUnit, Mat.map_ofFn]; exact h.lUnit A
  rUnit A := by rw [below_map le, Mat.rUnit, Mat.map_ofFn]; exact h.rUnit A

theorem below_compat (h : F ≤ E) (le : E ≤ K) : (d.below K).Compatible h where
  pull _ := by rw [below_twist le, below_twist (h.trans le), Divisor.pull_pull]
  incl _ := by
    rw [below_map le, below_map (h.trans le)]
    apply congrArg
    funext i y x
    exact LField.incl_incl h le _

end Data

section

variable {I : Type} {s : I → Scale} {R : I → Arith}

structure Exhausts (U : UFrame I) (d : ∀ i, Data (s i) (R i)) : Prop where
  good (F : LField) : ∀ᶠ i in U.f, (d i).Good F
  compatible {F E : LField} (le : F ≤ E) : ∀ᶠ i in U.f, (d i).Compatible le

theorem exhausts_full {d : ∀ i, Data (s i) (R i)} (hd : ∀ i, (d i).Full)
    (U : UFrame I) : Exhausts U d where
  good F := .of_forall fun i => (hd i).good F
  compatible le := .of_forall fun i => ⟨(hd i).pull le, (hd i).incl le⟩

theorem exhausts_below {U : UFrame I} {d : ∀ i, Data (s i) (R i)} (F : I → LField)
    (cofinal : ∀ E, ∀ᶠ i in U.f, E ≤ F i) (hd : ∀ i, (d i).Good (F i)) :
    Exhausts U (fun i => (d i).below (F i)) where
  good K := (cofinal K).mono fun i hi => Data.below_good (hd i) hi
  compatible le := (cofinal _).mono fun _ hi => Data.below_compat le hi

end
end OAI.NumberTheory.Langlands.OC
