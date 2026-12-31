module

public import OAI.NumberTheory.Langlands.AcOp
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Opposite biproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.bipro

open scoped Ac

variable {C : Ac} {I J : Type*} [Finite I] [Finite J] (X : I → C)

theorem op_ext_out {U : C.op} {f g : Mor (bipro X).op U}
    (h : ∀ i, (proj X i).op ≫ₐ f = (proj X i).op ≫ₐ g) : f = g := by
  have hu : f.unop = g.unop := ext_in fun i => h i
  exact hu

private theorem op_proj_lift (i : I) :
    (proj X i).op ≫ₐ lift (fun j => (incl X j).op) = incl (fun i => (X i).op) i := by
  refine ext_in fun j => ?_
  rw [Mor.seq_assoc, lift_proj, ← Mor.op_seq]
  obtain rfl | h := eq_or_ne i j
  · simp
  · rw [incl_proj_ne _ h, incl_proj_ne _ h.symm, Mor.op_zero]

def opIso : IsoA (bipro X).op (bipro fun i => (X i).op) where
  hom := lift fun i => (incl X i).op
  inv := desc fun i => (proj X i).op
  hom_inv := op_ext_out X fun i => by
    rw [← Mor.seq_assoc, op_proj_lift, incl_desc, Mor.seq_aid]
  inv_hom := ext_out fun i => by rw [incl_desc_seq, op_proj_lift, Mor.seq_aid]

@[simp] theorem opIso_hom_proj (i) :
    (opIso X).hom ≫ₐ proj _ i = (incl X i).op :=
  lift_proj ..

@[simp] theorem incl_opIso_inv (i) :
    incl _ i ≫ₐ (opIso X).inv = (proj X i).op :=
  incl_desc ..

@[simp] theorem op_proj_opIso_hom (i) :
    (proj X i).op ≫ₐ (opIso X).hom = incl (fun i => (X i).op) i :=
  op_proj_lift ..

@[simp] theorem opIso_inv_op_incl (i) :
    (opIso X).inv ≫ₐ (incl X i).op = proj (fun i => (X i).op) i := by
  rw [← opIso_hom_proj, IsoA.inv_hom_seq]

variable {X} {Y : J → C}

/-- For naturality of `opIso`, compare entries. -/
theorem op_seq_opIso (f : Mor (bipro X) (bipro Y))
    (g : Mor (bipro fun j => (Y j).op) (bipro fun i => (X i).op))
    (h : ∀ j i, (entry f j i).op = entry g i j) :
    f.op ≫ₐ (opIso X).hom = (opIso Y).hom ≫ₐ g := by
  refine op_ext_out Y fun j => ext_in fun i => ?_
  rw [← Mor.seq_assoc _ (opIso Y).hom, op_proj_opIso_hom]
  simp only [Mor.seq_assoc, opIso_hom_proj]
  rw [← Mor.seq_assoc, ← Mor.op_seq, ← Mor.op_seq]
  exact h j i

end OAI.NumberTheory.Langlands.bipro
