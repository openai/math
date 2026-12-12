module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
public import OAI.NumberTheory.Transcendence.Curves.Cover.BaseChange

/-!
# Taylor series under base extension
-/

public section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.Change

variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)

@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a

@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a

section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}

theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]

end

variable {R : Type} [CommRing R] {ι' : k' →+* R}

@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _

theorem taylor_pt_symm (p : A.Pt (ι'.comp σ)) (a : A) :
    B.taylor ((e.pt ι').symm p) (e a) = A.taylor p a := by
  simp

end OAI.NumberTheory.Transcendence.Curves.Cover.Change
