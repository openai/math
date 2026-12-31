module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Coordinates
public import Mathlib.RingTheory.WittVector.Teichmuller

/-! The rung coordinate section at a center in raw matrix space. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open Profile Gauge

variable {R : Roster} {S : Shape R} {A B : Type} [CommRing A] [CommRing B]

def rungEquiv : ((i : R.I) × (S.profile i).SliceIdx) ≃ S.Rung :=
  Equiv.ofBijective _ bijective_toRung

/-- The unipotent used to shift the vertex data. -/
def shear (z : S.Rung → A) : S.Matrices A :=
  fun i => (fun j => ((S.profile i).step j).upper (fun r => z (toRung ⟨i,j,r⟩)), 1)

lemma mul_shear (x : S.Matrices A) (z : S.Rung → A) (i) :
    (x * shear z) i = (x i).shift (fun r => z (toRung ⟨i,r⟩)) :=
  Prod.ext rfl (mul_one _)

lemma shear_zero : shear (0 : S.Rung → A) = 1 :=
  funext fun _ => Prod.ext (funext fun _ => Step.upper_zero _) rfl

lemma shear_add (z w : S.Rung → A) : shear (z + w) = shear z * shear w :=
  funext fun _ => Prod.ext (funext fun _ => Step.upper_add _ _ _) (mul_one _).symm

lemma shear_neg (z : S.Rung → A) : shear (-z) = (shear z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← shear_add,neg_add_cancel,shear_zero]

lemma map_shear (f : A →+* B) (z : S.Rung → A) :
    Matrices.map f (shear z) = shear (f ∘ z) :=
  funext fun _ => Prod.ext (funext fun _ => Step.map_upper ..) (map_one _)

lemma shear_entry (z : S.Rung → A) (b : S.Block) e i j :
    (matrix ((shear z).block b) - 1) e i j =
      if h : Entry.Divided ⟨b,e,i,j⟩ then z ⟨_,h⟩ else 0 := by
  rcases b with ⟨a,p⟩|a
  · let s := (S.profile a).step p
    change (matrix (s.upper (R := A) (fun r => z (toRung ⟨a,p,r⟩))) - 1) e i j = _
    rw [Step.matrix_upper,add_sub_cancel_left,Step.off,Matrix.of_apply]
    by_cases h : Entry.Divided (S := S) ⟨.inl ⟨a,p⟩,e,i,j⟩
    · rw [dite_eq_left h,dite_eq_left (show s.High e i ∧ ¬ s.High e j from h)]
      have he : e = s.factor := s.factor_of_mixed h.1 h.2
      subst e
      rfl
    rw [dite_eq_right h,dite_eq_right (show ¬ (s.High e i ∧ ¬ s.High e j) from h)]
  · change (matrix (1 : Gauge R.n R.E A) - 1) e i j = _
    rw [map_one,sub_self,dite_eq_right]; swap; exact id
    rfl

/-- Shift factor in full Witt matrices. -/
def rise (z : S.Rung → A) : S.Matrices (WittVector R.p A) :=
  shear (WittVector.teichmuller R.p ∘ z)

@[simp] lemma rise_zero : rise (0 : S.Rung → A) = 1 := by simp [rise, shear_zero]

lemma map_rise (f : A →+* B) (z : S.Rung → A) :
    Matrices.map (WittVector.map f) (rise z) = rise (f ∘ z) := by
  rw [rise,map_shear,rise]
  exact congrArg shear (funext fun _ => WittVector.map_teichmuller ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
