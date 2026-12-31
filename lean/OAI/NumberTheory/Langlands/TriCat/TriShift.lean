module

public import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Iterating suspension on objects

We make one choice of shift of each object.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Limits

variable {C D : TriCat}

variable (C)

/-- A chosen shift of an object. -/
def shift (X : C) (n : ℤ) : C :=
  Int.inductionOn' (motive := fun _ => C) n 0 X
    (fun _ _ Y => (C.exists_susp Y).choose) (fun _ _ Y => (C.exists_loop Y).choose)

@[simp] lemma shift_zero (X : C) : C.shift X 0 = X :=
  Int.inductionOn'_self (motive := fun _ => C)

lemma susp_shift (X : C) (n : ℤ) : C.susp (C.shift X n) (C.shift X (n+1)) := by
  by_cases h : 0 ≤ n
  · unfold shift
    rw [Int.inductionOn'_add_one h]
    exact (C.exists_susp _).choose_spec
  · set m := n + 1
    rw [show n = m - 1 by omega]
    unfold shift
    rw [Int.inductionOn'_sub_one (by omega)]
    exact (C.exists_loop _).choose_spec

lemma susp_shift' (X : C) (n : ℤ) : C.susp (C.shift X (n-1)) (C.shift X n) := by
  simpa using C.susp_shift X (n-1)

lemma shift_one (X : C) : C.susp X (C.shift X 1) := by simpa using C.susp_shift X 0

lemma shift_neg_one (X : C) : C.susp (C.shift X (-1)) X := by simpa using C.susp_shift' X 0

/-- Induct an invariant along the shift axis. -/
lemma shift_ind {p : ℤ → Prop} (h : p 0) (step : ∀ n, p n ↔ p (n+1)) (n : ℤ) : p n :=
  Int.inductionOn' n 0 h (fun i _ => (step i).mp)
    (fun i _ => (by simpa using (step (i-1)).mpr))

variable {C} {X Y Z : C}

lemma susp.iso_iff {X' Y' : C} (hx : C.susp X X') (hy : C.susp Y Y') :
    Nonempty (X ≅ Y) ↔ Nonempty (X' ≅ Y') :=
  ⟨fun e => (hx.of_iso e.some (.refl _)).iso hy,
   fun e => (hx.of_iso (.refl _) e.some).iso' hy⟩

lemma shift_iso (e : X ≅ Y) (n : ℤ) : Nonempty (C.shift X n ≅ C.shift Y n) := by
  refine shift_ind (p := fun n => Nonempty (C.shift X n ≅ C.shift Y n)) ?_
    (fun _ => (C.susp_shift _ _).iso_iff (C.susp_shift _ _)) n
  simpa using Nonempty.intro e

lemma shift_add (C : TriCat) (X : C) (m n : ℤ) :
    Nonempty (C.shift X (m+n) ≅ C.shift (C.shift X m) n) := by
  refine shift_ind (p := fun n => Nonempty (C.shift X (m+n) ≅ C.shift (C.shift X m) n))
    ?_ ?_ n
  · rw [add_zero, shift_zero]; exact ⟨.refl _⟩
  · intro i; rw [← add_assoc]
    exact (C.susp_shift _ _).iso_iff (C.susp_shift _ _)

lemma ext.shift (h : C.ext X Y Z) (n : ℤ) :
    C.ext (C.shift X n) (C.shift Y n) (C.shift Z n) := by
  refine shift_ind (p := fun n => C.ext (C.shift X n) (C.shift Y n) (C.shift Z n)) ?_ ?_ n
  · simpa using h
  · intro i
    symm
    exact (C.susp_shift _ _).ext_iff (C.susp_shift _ _) (C.susp_shift _ _)

lemma Exact.shift {F : C ⥤ D} (hf : Exact F) (X : C) (n : ℤ) :
    Nonempty (F.obj (C.shift X n) ≅ D.shift (F.obj X) n) := by
  refine shift_ind (p := fun n => Nonempty (F.obj (C.shift X n) ≅ D.shift (F.obj X) n))
    ?_ (fun _ => ((C.susp_shift _ _).map hf).iso_iff (D.susp_shift _ _)) n
  rw [shift_zero, shift_zero]; exact ⟨.refl _⟩

end OAI.NumberTheory.Langlands.TriCat
