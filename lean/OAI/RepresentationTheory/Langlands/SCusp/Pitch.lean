module

public import OAI.RepresentationTheory.Langlands.SCusp.Discord

/-!
# Determinant linearization
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]


omit [LocalFld K] in
private lemma det_poly (r : integers K) (B : M n (integers K)) :
    ∃ c, (1 + r • B).det = 1 + B.trace * r + c * r^2 :=
  ⟨_,Matrix.det_one_add_smul _ _⟩

lemma Leap.det {m : ℤ} {g : GP n K} {a : M n (resField K)}
    (ht : 0 < (m : ℝ)) (h : Leap 0 m g a) :
    Foil m (g.val.det - 1) a.trace := by
  let r : integers K := ⟨key K ^ m, by
    change ‖_‖ ≤ 1
    rw [← radius_int, ← radius_zero K]
    exact (radius_anti K ht).le⟩
  have e (i j) := Foil.factor (i:=m)
    (show ‖(g.val-1) i j‖ ≤ _ by simpa [cost] using (h.film i j).le)
  choose b hb using e
  let B := Matrix.of b
  let f := (integers K).subtype
  have eq : g.val - 1 = f.mapMatrix (r • B) :=
    Matrix.ext (fun i j => hb i j)
  have et : (g.val - 1).trace = f B.trace * f r := by
    rw [eq]
    unfold Matrix.trace
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have eg : g.val = f.mapMatrix (1 + r • B) := by
    rw [map_add,map_one, ← eq,add_sub_cancel]
  obtain ⟨c,ec⟩ := det_poly r B
  have eg' : g.val.det - 1 = (g.val - 1).trace + f c * f r ^ 2 := by
    rw [et,eg, ← RingHom.map_det,ec]
    simp; abel
  rw [eg', sq]
  have fr : Foil m (f r) 1 := Foil.pow _
  have fc := (Foil.at_zero c).mul (fr.mul fr)
  rw [zero_add] at fc
  have e' := h.film.trace.add (fc.drop (lt_add_of_pos_right _ ht))
  rw [add_zero] at e'
  exact e'

end OAI.RepresentationTheory.Langlands.SCusp
