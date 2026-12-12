module

public import OAI.NumberTheory.Transcendence.Groups.RSys.RegularBlock
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import OAI.NumberTheory.Transcendence.Groups.Affine.Units

/-! Simultaneous Kummer matrices. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Kummer

open Groups Matrix

variable {R S : Type} [CommRing R] [CommRing S]

/-- Affine transformation. -/
def entry (a : Rˣ) (b : R) : GL (Fin 2) R where
  val := !![a.val, b; 0, 1]
  inv := !![(a⁻¹ : Rˣ), -((a⁻¹ : Rˣ).val * b); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

@[simp] theorem entry_val (a : Rˣ) (b : R) :
    (entry a b).val = !![a.val, b; 0, 1] := rfl

@[simp] theorem entry_one_zero : entry (1 : Rˣ) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem entry_mul (a c : Rˣ) (b d : R) :
    entry a b * entry c d = entry (a * c) (a * d + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

theorem entry_inv (a : Rˣ) (b : R) :
    (entry a b)⁻¹ = entry a⁻¹ (-((a⁻¹ : Rˣ).val * b)) := Units.ext rfl

theorem map_entry (a : Rˣ) (b : R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (entry a b) = entry (Units.map σ a) (σ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable {X : Type} [Preaffine X]

@[fun_prop] theorem regular_entry {a : X → ℂˣ} {b : X → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => entry (a x) (b x)) := by
  rw [regular_units_iff]
  constructor
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_val, Fin.isValue, of_apply, cons_val_zero,
      Fin.zero_eta, cons_val_one, Fin.mk_one] <;> fun_prop
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_inv, entry_val, Fin.isValue, of_apply,
      cons_val_zero, Fin.zero_eta, cons_val_one, Fin.mk_one] <;> fun_prop

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Rows (ι : Type) := Σ _ : ι, Fin 2

def point (a : Rˣ) (b : ι → R) : GL (Rows ι) R :=
  glBlock (fun i => entry a (b i))

@[simp] theorem point_one_zero : point (1 : Rˣ) (0 : ι → R) = 1 := by
  unfold point
  simp
  exact map_one (glBlock (d := fun _ : ι => Fin 2) (R := R))

theorem point_mul (a c : Rˣ) (b d : ι → R) :
    point a b * point c d = point (a * c) (a.val • d + b) := by
  unfold point
  rw [← map_mul]
  exact congrArg glBlock (funext fun _ => entry_mul ..)

theorem point_inv (a : Rˣ) (b : ι → R) :
    (point a b)⁻¹ = point a⁻¹ (-((a⁻¹ : Rˣ).val • b)) := by
  unfold point
  rw [← map_inv]
  exact congrArg glBlock (funext fun _ => entry_inv ..)

@[simp] theorem point_apply (a : Rˣ) (b : ι → R) (i : ι) (j k : Fin 2) :
    (point a b).val ⟨i,j⟩ ⟨i,k⟩ = !![a.val,b i;0,1] j k :=
  by simp [point]

theorem map_point (a : Rˣ) (b : ι → R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (point a b) = point (Units.map σ a) (σ ∘ b) := by
  simp [point, map_glBlock, map_entry]

@[fun_prop] theorem regular_point {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => point (a x) (b x)) :=
  regular_glBlock.comp (regular_pi fun i => regular_entry ha ((regular_apply i).comp hb))

variable (ι) in
def group : Subgroup (GL (Rows ι) ℂ) where
  carrier := Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2)
  one_mem' := ⟨(1,0), point_one_zero⟩
  mul_mem' := by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨(_,_), (point_mul ..).symm⟩
  inv_mem' := by rintro _ ⟨_,rfl⟩; exact ⟨(_,_), (point_inv ..).symm⟩

theorem point_mem (a : ℂˣ) (b : ι → ℂ) : point a b ∈ group ι :=
  ⟨(a,b),rfl⟩

def elt (a : ℂˣ) (b : ι → ℂ) : group ι :=
  ⟨point a b, point_mem ..⟩

section
variable (ι)

theorem group_range :
    (group ι : Set (GL (Rows ι) ℂ)) = Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2) := rfl

theorem group_closed : ZClosed (group ι : Set (GL (Rows ι) ℂ)) := by
  apply ZConstructible.zClosed_subgroup
  rw [group_range]
  exact Regular.zConstructible_range (by fun_prop)

theorem group_irreducible : ZIrreducible (group ι : Set (GL (Rows ι) ℂ)) := by
  rw [group_range, ← Set.image_univ, ← Set.univ_prod_univ]
  exact (zIrreducible_univ_units.prod zIrreducible_univ_pi_complex).image (by fun_prop)

theorem group_connected : ZConnected (group ι : Set (GL (Rows ι) ℂ)) :=
  (group_irreducible _).zConnected

theorem group_definedOver : DefinedOver ℚ (group ι : Set (GL (Rows ι) ℂ)) := by
  intro σ _
  rintro _ ⟨⟨a,b⟩, rfl⟩
  change GeneralLinearGroup.map σ.toRingHom (point a b) ∈ group ι
  rw [map_point]
  exact point_mem ..

end

@[simp] theorem elt_one_zero : elt 1 (0 : ι → ℂ) = 1 := Subtype.ext point_one_zero

theorem elt_mul (a c : ℂˣ) (b d : ι → ℂ) :
    elt a b * elt c d = elt (a * c) (a.val • d + b) := Subtype.ext (point_mul ..)

@[fun_prop] theorem regular_elt {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => elt (a x) (b x)) :=
  (regular_point ha hb).subtype_mk _

/-- Characters are powers of the scaling parameter. -/
theorem char_eq (χ : group ι →* ℂˣ) (h : Regular χ) :
    ∃ m : ℤ, ∀ a b, χ (elt a b) = a ^ m := by
  have hd : Regular (fun a => χ (elt a 0)) :=
    h.comp (regular_elt regular_id' regular_const)
  obtain ⟨m,hm⟩ := hd.exists_zpow_units (by simp)
  refine ⟨m, fun a b => ?_⟩
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  have eq : elt u 0 * elt 1 b = elt 1 b * (elt 1 b * elt u 0) := by
    simp [elt_mul, u, two_smul ℂ]
  have hb : χ (elt 1 b) = 1 := by
    have := congrArg χ eq.symm
    rw [map_mul, map_mul, map_mul, mul_comm _ (χ _)] at this
    exact mul_right_cancel (this.trans (one_mul _).symm)
  rw [show elt a b = elt 1 b * elt a 0 by simp [elt_mul], map_mul, hb, one_mul, hm]

end OAI.NumberTheory.Transcendence.Exponential.Kummer
