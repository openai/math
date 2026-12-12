module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Hcell

/-!
# Cohomology of cells with sheaf coefficients

Some notation for the cohomology of Rsections applied to cells, and in
particular for constant coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J}



namespace Sites

abbrev constants (S : Sites J) (A : Type*) [AddCommGroup A] :=
  Coeffs.const S (Cx.single 0 A)

abbrev H (S : Sites J) (W : Cell J) (A : Type*) [AddCommGroup A] (i : ℤ) :=
  (S.constants A).hcell W i

variable {A : Type*} {B : Type*} {C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

namespace Map

def contra (f : T.Map S) (W : Cell J) (i : ℤ) (a : A →+ B) :
    S.H W A i →+ T.H W B i :=
  (Coeffs.Arrow.const f (Cx.single.map 0 a)).hcell W i

variable (W : Cell J) (i : ℤ)

@[simp]
lemma contra_id :
    (id S).contra W i (AddMonoidHom.id A) = AddMonoidHom.id _ := by
  rw [contra, Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.hcell_id]

lemma contra_comp (f : T.Map S) (g : U.Map T) (a : A →+ B) (b : B →+ C) :
    (f.comp g).contra W i (b.comp a) = (g.contra W i b).comp (f.contra W i a) := by
  rw [contra, Cx.single.map_comp, Coeffs.Arrow.const_comp, Coeffs.Arrow.hcell_comp]
  rfl

lemma contra_comp_apply (f : T.Map S) (g : U.Map T) (a : A →+ B) (b : B →+ C) (x) :
    (f.comp g).contra W i (b.comp a) x = g.contra W i b (f.contra W i a x) := by
  rw [contra_comp]; rfl

def restrict (f : T.Map S) (W : Cell J) (A : Type*) [AddCommGroup A] (i : ℤ) :
    S.H W A i →+ T.H W A i :=
  (Coeffs.Arrow.const f (.id (Cx.single 0 A))).hcell W i

lemma restrict_eq (f : T.Map S) :
    f.restrict W A i = f.contra W i (AddMonoidHom.id A) := by
  rw [contra, Cx.single.map_id]; rfl

@[simp] lemma restrict_id : (id S).restrict W A i = AddMonoidHom.id _ := by
  rw [restrict_eq, contra_id]

@[simp]
lemma restrict_comp (f : T.Map S) (g : U.Map T) :
    (f.comp g).restrict W A i = (g.restrict W A i).comp (f.restrict W A i) := by
  rw [restrict_eq, restrict_eq, restrict_eq, ← contra_comp]
  rfl

lemma restrict_comp_apply (f : T.Map S) (g : U.Map T) (x) :
    (f.comp g).restrict W A i x = g.restrict W A i (f.restrict W A i x) := by
  rw [restrict_comp]; rfl

lemma restrict_contra (f : T.Map S) (g : U.Map T) (a : A →+ B) (x) :
    g.restrict W B i (f.contra W i a x) = (f.comp g).contra W i a x := by
  rw [restrict_eq, ← contra_comp_apply]
  rfl

lemma contra_restrict (f : T.Map S) (g : U.Map T) (a : A →+ B) (x) :
    g.contra W i a (f.restrict W A i x) = (f.comp g).contra W i a x := by
  rw [restrict_eq, ← contra_comp_apply]
  rfl

lemma contra_id_eq (a : A →+ B) :
    (id S).contra W i a = (Coeffs.Hom.const S (Cx.single.map 0 a)).hcell W i :=
by
  let m := Cx.single.map 0 a
  exact (congrArg (fun f => Coeffs.Arrow.hcell f W i)
    (show Coeffs.Arrow.const (id S) m = (Coeffs.Hom.const S m).arrow from rfl)).trans
      (Coeffs.Hom.hcell_arrow (Coeffs.Hom.const S m) W i)

lemma restrict_int (f : T.Map S) : f.restrict W ℤ i = f.hcellZ W i := rfl

end Map
end Sites
end OAI.NumberTheory.Transcendence
