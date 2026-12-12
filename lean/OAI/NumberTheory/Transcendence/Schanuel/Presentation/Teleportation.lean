module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Unitary
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# The complementary teleportation operation
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross
variable {X A : Type}

/-- Selector and presentation, to receive the teleportation operation. -/
abbrev control (m : PortLayout) : Layout Plane (Bool × m.port) := m.scene (wall 0) Bool

lemma control_supp (m : PortLayout) : (control m).supp ⊆ m.sites.image wall := by
  refine (m.scene_supp ..).trans ?_
  rw [Finset.insert_eq_of_mem (Finset.mem_image_of_mem wall m.zero_mem_sites)]

variable [Fintype X]

def atten (X : Type) [Fintype X] : ℝ := (Real.sqrt (Fintype.card X))⁻¹

lemma atten_pos (X : Type) [Fintype X] [Nonempty X] : 0 < atten X := by unfold atten; positivity

/-- Two modes: transmit to the hub or prepare a normalized tensor. -/
def shuttle (M : Matrix X A ℂ) (v : A) : Matrix (X × A) (Bool × A) ℂ :=
  Matrix.of fun x b =>
    if b.1 then (if b.2 = v then atten X * M x.1 x.2 else 0)
    else if x.2 = v then M x.1 b.2 else 0

lemma shuttle_tp (m : PortLayout) (p : Plane) {M : Matrix X m.port ℂ} {a : ℝ}
    (h : TP (m.scene p X) (vec M) a) (v : m.port) :
    TP ((m.scene p X).prod (control m)) (vec (shuttle M v)) (a + 2 * m.rad) := by
  let K := m.bank.prod (m.bank.prod (control m))
  let f (i : m.port) := (v,false,i)
  let g (i : m.port) := (i,true,v)
  let R := policy ℂ f + (atten X : ℂ) • policy ℂ g
  have hR : TP K (vec R) (2 * m.rad) := by
    have u : TP K (vec (policy ℂ f)) 0 :=

      by apply Layout.Pure.tp; exact policy_pure (fun _ _ _ r => ⟨m.bank.refl _ v,fun _ => rfl,r⟩)
    have w : TP K (vec (policy ℂ g)) 0 :=
      by apply Layout.Pure.tp; exact policy_pure (fun _ _ _ r => ⟨r,fun _ => rfl,m.bank.refl _ v⟩)
    refine (u.add (w.smul (atten X : ℂ)) (w := 2 * m.rad) ?_).mono (by simp)
    apply (wallWidth m.sites m.sites_nonempty (fun _ => m.le_rad)).subset
    rw [← Finset.coe_image]
    exact (Layout.supp_prod ..).trans (Set.union_subset m.bank_supp
      ((Layout.supp_prod ..).trans (Set.union_subset m.bank_supp (control_supp m))))
  refine ((tp_mul h hR).pull (M := (m.scene p X).prod (control m))
    (f := fun x => (x.1.1,x.1.2,x.2))
    (fun _ _ _ r => ⟨r.1.1,r.1.2,r.2⟩)).congr ?_
  rintro ⟨⟨x,i⟩,b,j⟩
  cases b
  · by_cases k : i = v <;> simp [R, policy, f,g, vec, Matrix.mul_apply, shuttle,k,@eq_comm _ v]
  · by_cases k : j = v <;>
      simp [R, policy, f,g, vec, Matrix.mul_apply, shuttle,k,@eq_comm _ v,mul_comm]

variable [Fintype A] {M : Matrix X A ℂ}

lemma shuttle_through (v : A) (w : Bool × A → ℂ) (x : X × A) :
    (shuttle M v *ᵥ w) x =
      (if x.2 = v then (M *ᵥ (fun i => w (false,i))) x.1 else 0) +
      (w (true,v) • (atten X : ℂ) • vec M) x := by
  by_cases h : x.2 = v <;>
    simp [mulVec,dotProduct,Fintype.sum_prod_type,shuttle,h,vec,mul_comm,add_comm]

lemma fresh_eu (h : OrthonormalRows M) : eu (vec M) = Real.sqrt (Fintype.card X) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (eu_nonneg _), ← sq, eu_sq,
    Fintype.sum_prod_type]
  have q x : ∑ i, ‖M x i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [Matrix.mul_apply,Complex.mul_conj'] using congr_fun (congr_fun h.eq x) x
  simp [vec,q]

lemma shuttle_op [Nonempty X] (h : OrthonormalRows M) (v : A) : Op (shuttle M v) 2 := by
  refine ⟨by norm_num, fun w => ?_⟩
  let y := M *ᵥ (fun i => w (false,i))
  have hy : eu y ≤ eu w := by
    have o : Op M 1 := (op_iff ..).mpr (Spectrum.norm_le_one h.eq)
    refine (o.2 _).trans ?_
    rw [one_mul]
    exact eu_comp_le w (f := Prod.mk false) (by simp [Injective])
  let z (x : X × A) := if x.2 = v then y x.1 else 0

  have hz : eu z ≤ eu w := by
    apply le_trans _ hy
    apply le_of_sq_le_sq _ (eu_nonneg _)
    simp [eu_sq,Fintype.sum_prod_type,z,apply_ite (‖·‖),ite_pow]
  rw [show shuttle M v *ᵥ w = z + _ from funext (shuttle_through v w), two_mul]
  apply (eu_add ..).trans
  rw [eu_smul,eu_smul,fresh_eu h,Complex.norm_real,Real.norm_of_nonneg (atten_pos X).le,
    atten,inv_mul_cancel₀ (by positivity),mul_one]
  exact add_le_add hz (norm_le_eu ..)
