module

public import OAI.NumberTheory.Langlands.FRepMatrix

/-!
# Basic notation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

abbrev M (n k : Type) := Matrix n n k

abbrev Gl (n k : Type) [Fintype n] [DecidableEq n] [Field k] :=
  (M n k)ˣ

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k]

@[instance_reducible]
def taut (G : Subgroup (Gl n k)) : FRep k G :=
  .ofMatrix ((Units.coeHom _).comp G.subtype)

theorem taut_ρ {G : Subgroup (Gl n k)} (g : G) :
    (taut G).ρ g = Matrix.toLin' (g.val.val) := rfl

theorem taut_toMatrix {G : Subgroup (Gl n k)} (g : G) :
    (taut G).toMatrix (Pi.basisFun ..) g = g.val.val :=
  DFunLike.congr_fun (FRep.toMatrix_ofMatrixBasis _) g

section

variable {A : Type*} [Group A]

/-- Conjugate `x G x⁻¹`. -/
def changeGrp (G : Subgroup A) (x : A) : Subgroup A :=
  G.map (MulAut.conj x).toMonoidHom

@[simp]
theorem mem_changeGrp {G : Subgroup A} {x y : A} :
    y ∈ changeGrp G x ↔ x⁻¹ * y * x ∈ G := by
  rw [changeGrp, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨z,h,rfl⟩
    simpa [mul_assoc] using h
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

@[simp]
theorem changeGrp_changeGrp (G : Subgroup A) (x y : A) :
    changeGrp (changeGrp G x) y = changeGrp G (y*x) := by
  ext
  simp [mul_assoc]

end

def glCongr {l : Type} [Field l] (e : k ≃+* l) : Gl n k ≃* Gl n l :=
  Units.mapEquiv e.mapMatrix.toMulEquiv

@[simp]
theorem coe_glCongr {l : Type} [Field l] (e : k ≃+* l) (g : Gl n k) :
    (glCongr e g).val = g.val.map e := rfl

@[simp]
theorem symm_glCongr {l : Type} [Field l] (e : k ≃+* l) :
    (glCongr (n := n) e).symm = glCongr e.symm := rfl

def Over (B : Subfield k) (g : Gl n k) : Prop :=
  ∀ i j, g.val i j ∈ B

namespace Over

variable {B : Subfield k} {x y : Gl n k}

theorem mono (hx : Over B x) {C : Subfield k} (h : B ≤ C) : Over C x :=
  fun i j => h (hx i j)

theorem one : Over B (1 : Gl n k) := by
  intro i j
  simp only [Units.val_one, Matrix.one_apply]
  split <;> simp

theorem mul (hx : Over B x) (hy : Over B y) : Over B (x*y) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (hx ..) (hy ..)

theorem iff_mem : Over B x ↔ x ∈ (Units.map B.subtype.mapMatrix.toMonoidHom).range := by
  constructor
  · intro h
    let b : M n B := Matrix.of fun i j => ⟨_, h i j⟩
    have hb : B.subtype.mapMatrix b = x.val := rfl
    have hu : IsUnit b := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← B.subtype.injective.ne_iff,
        map_zero, RingHom.map_det, hb, ← isUnit_iff_ne_zero,
        ← Matrix.isUnit_iff_isUnit_det]
      exact x.isUnit
    exact ⟨hu.unit, Units.ext hb⟩
  · rintro ⟨z,rfl⟩
    exact fun i j => (z.val i j).2

theorem inv (hx : Over B x) : Over B x⁻¹ :=
  iff_mem.2 (inv_mem (iff_mem.1 hx))

end Over

end OAI.NumberTheory.Langlands.GM
