module

public import OAI.NumberTheory.Langlands.MGL.BasicLemmas
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# The diagram involution

Preserves the standard Borel and torus, switches the simple roots end-for-end (with
**minus** in the root parameters). Use e.g. to transport Whittaker characters to
their inverse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {R : Type} [CommRing R]

lemma diagram_aux (g : MGL n R) :
    long n R * contragredient (long n R * contragredient g * long n R) * long n R = g := by
  rw [map_mul, map_mul, contragredient_long, contragredient_contragredient,
    mul_assoc, mul_assoc, long_mul_long, mul_one, ← mul_assoc, long_mul_long, one_mul]

/-- Diagram automorphism: conjugate the contragredient by the long Weyl element.
This version has sign `-` on simple root parameters. -/
def diagram : MGL n R ≃* MGL n R where
  toFun x := long n R * contragredient x * long n R
  invFun x := long n R * contragredient x * long n R
  left_inv := diagram_aux
  right_inv := diagram_aux
  map_mul' x y := by
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (long n R) (long n R), long_mul_long, one_mul]

lemma diagram_apply (g : MGL n R) :
    diagram g = long n R * contragredient g * long n R := rfl

@[simp]
lemma diagram_symm : (diagram (n := n) (R := R)).symm = diagram := rfl

@[simp]
lemma diagram_diagram (g : MGL n R) : diagram (diagram g) = g := diagram_aux g

lemma diagram_entry (g : MGL n R) (i j : Fin n) :
    (diagram g).val i j = (g⁻¹).val j.rev i.rev := by
  rw [diagram_apply, mul_long_apply, long_mul_apply, contragredient_apply, val_transpose,
    Matrix.transpose_apply]

lemma long_mul_contragredient (g : MGL n R) :
    long n R * contragredient g = diagram g * long n R := by
  rw [diagram_apply, mul_assoc (_ * _), long_mul_long, mul_one]

@[simp]
lemma det_diagram (g : MGL n R) : det (diagram g) = (det g)⁻¹ := by
  rw [diagram_apply, map_mul, map_mul, det_contragredient, mul_right_comm, ← map_mul,
    long_mul_long, map_one, one_mul]

lemma diagram_diag (a : Fin n → Rˣ) :
    diagram (diag a) = diag (fun i => (a i.rev)⁻¹) := by
  rw [diagram_apply, contragredient_diag, ← map_inv, long_mul_diag, mul_assoc,
    long_mul_long, mul_one]; rfl

@[simp]
lemma diagram_mem_borel (g : MGL n R) : diagram g ∈ borel n R ↔ g ∈ borel n R := by
  have aux (h : MGL n R) (hh : h ∈ borel n R) : diagram h ∈ borel n R := by
    refine mem_borel.mpr fun i j hij => ?_
    rw [diagram_entry]
    exact mem_borel.mp ((borel n R).inv_mem hh) (by simpa)
  exact ⟨fun h => by simpa using aux _ h, aux _⟩

@[simp]
lemma diagram_mem_unip (g : MGL n R) : diagram g ∈ unip n R ↔ g ∈ unip n R := by
  have aux (h : MGL n R) (hh : h ∈ unip n R) : diagram h ∈ unip n R := by
    rw [mem_unip_iff, diagram_mem_borel]
    refine ⟨unip_le_borel hh, fun i => ?_⟩
    rw [diagram_entry, diag_of_mem_unip ((unip n R).inv_mem hh)]
  exact ⟨fun h => by simpa using aux _ h, aux _⟩

lemma simpleSum_inv {g : MGL n R} (hg : g ∈ unip n R) :
    simpleSum (g⁻¹) = -simpleSum g := by
  rw [eq_neg_iff_add_eq_zero, ← simpleSum_mul ((unip n R).inv_mem hg) hg, inv_mul_cancel,
    simpleSum_one]

lemma simpleSum_diagram {g : MGL n R} (hg : g ∈ unip n R) :
    simpleSum (diagram g) = -simpleSum g := by
  rw [← simpleSum_inv hg]
  cases n with
  | zero => simp [simpleSum]
  | succ n =>
    rw [simpleSum_succ, simpleSum_succ]
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    rw [diagram_entry, Fin.rev_succ, Fin.rev_castSucc]
    rfl

end OAI.NumberTheory.Langlands.MGL
