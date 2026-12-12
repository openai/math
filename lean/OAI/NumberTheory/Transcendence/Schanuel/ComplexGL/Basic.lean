module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Invertible complex matrices

Some notation for complex gates, used in the Schanuel thermal argument.
These act by left multiplication (column vectors).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix

abbrev ComplexGL (Q : Type) [Fintype Q] [DecidableEq Q] := GL Q ℂ

namespace ComplexGL

variable {Q R T : Type} [Fintype Q] [Fintype R] [Fintype T]
  [DecidableEq Q] [DecidableEq R] [DecidableEq T]

def wire (e : Q ≃ R) : ComplexGL Q ≃* ComplexGL R := Groups.glReindex e
def perm : Equiv.Perm Q →* ComplexGL Q := permMatrixHom.toHomUnits

def block : (Q → ComplexGL R) →* ComplexGL (Q × R) :=
  (wire (Equiv.prodComm ..)).toMonoidHom.comp glBlockDiagonal

def diag : (Q → ℂˣ) →* ComplexGL Q :=
  MonoidHom.toHomUnits
    { toFun := fun d => diagonal fun i => (d i : ℂ)
      map_one' := diagonal_one
      map_mul' := fun _ _ => (diagonal_mul_diagonal ..).symm }

def wave (f : Q → ℂ) : ComplexGL Q :=
  diag fun i => Units.mk0 _ (Complex.exp_ne_zero (f i))

def Uni (g : ComplexGL Q) : Prop := g.val ∈ Matrix.unitaryGroup Q ℂ

def additive {i j : Q} (h : i ≠ j) (c : ℂ) : ComplexGL Q where
  val := transvection i j c
  inv := transvection i j (-c)
  val_inv := by simp [transvection_mul_transvection_same i j h]
  inv_val := by simp [transvection_mul_transvection_same i j h]

@[simp] lemma wire_apply (e : Q ≃ R) (g : ComplexGL Q) (i j : R) :
    (wire e g).val i j = g.val (e.symm i) (e.symm j) := rfl

@[simp] lemma wire_symm (e : Q ≃ R) : (wire e).symm = wire e.symm := rfl

@[simp] lemma perm_apply (e : Equiv.Perm Q) (i j : Q) :
    (perm e).val i j = if i = e j then 1 else 0 := by
  simp [perm, Equiv.Perm.permMatrix, Equiv.symm_apply_eq]

@[simp] lemma block_apply (g : Q → ComplexGL R) (i j : Q × R) :
    (block g).val i j = if i.1 = j.1 then (g i.1).val i.2 j.2 else 0 := by
  simp [block, blockDiagonal_apply]

@[simp] lemma diag_val (d : Q → ℂˣ) :
    (diag d).val = diagonal fun i => (d i : ℂ) := rfl

@[simp] lemma wave_val (f : Q → ℂ) :
    (wave f).val = diagonal fun i => Complex.exp (f i) := rfl

@[simp] lemma additive_val {i j : Q} (h : i ≠ j) (c : ℂ) :
    (additive h c).val = transvection i j c := rfl

lemma kron_apply (g : ComplexGL Q) (h : ComplexGL R) (i j : Q × R) :
    (g.kronecker h).val i j = g.val i.1 j.1 * h.val i.2 j.2 := rfl

lemma kron_mul (g g' : ComplexGL Q) (h h' : ComplexGL R) :
    (g * g').kronecker (h * h') = g.kronecker h * g'.kronecker h' :=
  Groups.glTens.map_mul (g, h) (g', h')

lemma kron_inv (g : ComplexGL Q) (h : ComplexGL R) :
    (g⁻¹).kronecker (h⁻¹) = (g.kronecker h)⁻¹ := rfl

lemma perm_mul_apply (e : Equiv.Perm Q) (g : ComplexGL Q) (i j : Q) :
    (perm e * g).val i j = g.val (e.symm i) j := by
  simp [mul_apply, ← Equiv.symm_apply_eq]

lemma mul_perm_apply (g : ComplexGL Q) (e : Equiv.Perm Q) (i j : Q) :
    (g * perm e).val i j = g.val i (e j) := by
  simp [mul_apply]

lemma perm_conj (e : Equiv.Perm Q) (g : ComplexGL Q) :
    perm e * g * (perm e)⁻¹ = wire e g := by
  ext
  rw [← map_inv, mul_perm_apply, perm_mul_apply]
  rfl

lemma block_const (g : ComplexGL R) :
    block (fun _ : Q => g) = (1 : ComplexGL Q).kronecker g := by
  ext
  rw [kron_apply, block_apply]
  simp [one_apply]

lemma wire_diag (e : Q ≃ R) (d : Q → ℂˣ) :
    wire e (diag d) = diag (d ∘ e.symm) := by
  ext; simp [diagonal_apply]

lemma wire_wave (e : Q ≃ R) (f : Q → ℂ) :
    wire e (wave f) = wave (f ∘ e.symm) :=
  wire_diag ..

lemma diag_kron (d : Q → ℂˣ) (d' : R → ℂˣ) :
    (diag d).kronecker (diag d') = diag (fun i => d i.1 * d' i.2) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  rw [kron_apply]
  simp [diagonal_apply, ite_mul, mul_ite, ite_and]
  split_ifs <;> rfl

lemma block_diag (d : Q → R → ℂˣ) :
    block (fun i => diag (d i)) = diag (Function.uncurry d) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp [diagonal_apply, ite_and]

lemma wave_kron (f : Q → ℂ) (f' : R → ℂ) :
    (wave f).kronecker (wave f') = wave (fun i => f i.1 + f' i.2) := by
  unfold wave
  rw [diag_kron]
  refine congrArg diag (funext fun i => Units.ext ?_)
  exact (Complex.exp_add ..).symm

lemma block_wave (f : Q → R → ℂ) :
    block (fun i => wave (f i)) = wave (Function.uncurry f) :=
  block_diag ..

@[simp] lemma wave_zero : wave (0 : Q → ℂ) = 1 := by ext; simp [diagonal_apply, one_apply]

lemma wave_add (f g : Q → ℂ) : wave (f + g) = wave f * wave g := by
  apply Units.ext
  simp [Complex.exp_add, diagonal_mul_diagonal]

lemma wave_neg (f : Q → ℂ) : wave (-f) = (wave f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← wave_add, neg_add_cancel, wave_zero])

@[simp] lemma additive_zero {i j : Q} (h : i ≠ j) : additive h 0 = 1 :=
  Units.ext (transvection_zero ..)

lemma additive_add {i j : Q} (h : i ≠ j) (c d : ℂ) :
    additive h (c + d) = additive h c * additive h d :=
  Units.ext (transvection_mul_transvection_same _ _ h c d).symm

lemma additive_neg {i j : Q} (h : i ≠ j) (c : ℂ) :
    additive h (-c) = (additive h c)⁻¹ := Units.ext rfl

lemma wire_additive (e : Q ≃ R) {i j : Q} (h : i ≠ j) (c : ℂ) :
    wire e (additive h c) = additive (e.injective.ne h) c := by
  ext a b
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  simp [transvection, one_apply, single]

lemma diag_additive {i j : Q} (h : i ≠ j) (c : ℂ) (d : Q → ℂˣ) :
    diag d * additive h c * (diag d)⁻¹ = additive h ((d i / d j : ℂ) * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext a b
  simp [transvection, mul_add, add_mul, single]

  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : a = b <;> simp [one_apply, h]
  · split
    · next hab =>
        rcases hab with ⟨rfl,rfl⟩
        field_simp
    · rfl

lemma uni_iff {g : ComplexGL Q} : g.Uni ↔ (g⁻¹).val = (g.val)ᴴ := by
  rw [Uni, mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact ⟨fun h => g.inv_eq_of_mul_eq_one_right h, fun h => h ▸ g.mul_inv⟩

namespace Uni

protected lemma one : Uni (1 : ComplexGL Q) := (unitaryGroup Q ℂ).one_mem

protected lemma mul {g h : ComplexGL Q} (hg : g.Uni) (hh : h.Uni) : (g * h).Uni :=
  (unitaryGroup Q ℂ).mul_mem hg hh

protected lemma inv {g : ComplexGL Q} (hg : g.Uni) : (g⁻¹).Uni := by
  rw [uni_iff] at *
  rw [inv_inv, hg, conjTranspose_conjTranspose]

protected lemma perm (e : Equiv.Perm Q) : Uni (perm e) := by
  rw [uni_iff, ← map_inv]
  ext i j
  rw [perm_apply]
  simp [Equiv.eq_symm_apply, @eq_comm _ (e i) j]

protected lemma wire (e : Q ≃ R) {g : ComplexGL Q} (hg : g.Uni) : Uni (wire e g) := by
  rw [uni_iff, ← map_inv]
  ext; rw [wire_apply, uni_iff.mp hg]; simp

protected lemma kronecker {g : ComplexGL Q} {h : ComplexGL R} (hg : g.Uni) (hh : h.Uni) :
    Uni (g.kronecker h) := by
  rw [uni_iff, ← kron_inv]
  ext; rw [conjTranspose_apply, kron_apply, kron_apply, uni_iff.mp hg, uni_iff.mp hh]; simp

protected lemma block {g : Q → ComplexGL R} (hg : ∀ i, Uni (g i)) : Uni (block g) := by
  rw [uni_iff, ← map_inv]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [block_apply, Pi.inv_apply, uni_iff.mp (hg _)]
  by_cases e : i = j
  · subst j
    simp
  · simp [e, Ne.symm e]

protected lemma diag {d : Q → ℂˣ} (h : ∀ i, ‖(d i : ℂ)‖ = 1) : Uni (diag d) := by
  rw [uni_iff, ← map_inv]
  ext i j
  rw [diag_val]
  by_cases e : i = j
  · subst j; simp [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  · simp [e, Ne.symm e]

protected lemma wave {f : Q → ℂ} (h : ∀ i, (f i).re = 0) : Uni (wave f) := by
  apply Uni.diag
  intro i; simp [Complex.norm_exp, h]

end Uni
end ComplexGL

end OAI.NumberTheory.Transcendence.Schanuel
