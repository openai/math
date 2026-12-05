module

public import OAI.Yamabe.Index.TraceIdentities
public import OAI.Yamabe.E4.Quaternion
public import OAI.Yamabe.Monopole.QuaternionAd

namespace OAI

/-!
Universal clutching group and elementary character identities.

To compare disparate charge vectors, we use one group with a coordinate
for each possible charge k; the coordinate for zero is ignored.
Charge −1 doubles as positive spin. Last coordinate is negative spin.
No topology needed.
-/

@[expose] public noncomputable section

namespace Yamabe.Index.Character

open Monopole
open scoped Quaternion

abbrev U := (ℤ → Sp1) × Sp1

def ev (z : ℤ) : U →* Sp1 where
  toFun g := if z = 0 then 1 else g.1 z
  map_one' := by simp
  map_mul' := by intros; split <;> simp

@[simp] lemma ev_zero (g : U) : ev 0 g = 1 := by simp [ev]

/-- Universal clutch. -/
def clutch (u : Sp1) : U := (fun z => u ^ (-z), u⁻¹)

lemma ev_clutch (z : ℤ) (u : Sp1) : ev z (clutch u) = u ^ (-z) := by
  simp only [ev, clutch, MonoidHom.coe_mk, OneHom.coe_mk]
  split
  · subst z; simp
  · rfl

/-- Negative spin. -/
def negSpin (u : Sp1) : U := (1, u)

@[simp] lemma ev_negSpin (z : ℤ) (u : Sp1) : ev z (negSpin u) = 1 := by simp [ev, negSpin]

/-- Set negative spin equal to positive. -/
def diag (g : U) : U := (g.1, ev (-1) g)

@[simp] lemma ev_diag (z : ℤ) (g : U) : ev z (diag g) = ev z g := rfl

abbrev K := Fin 3 → ℤ

/-- Complex doublet trace. -/
def doublet (u : Sp1) : ℝ := 2 * (u : ℍ).re

@[simp] lemma doublet_one : doublet 1 = 2 := by simp [doublet]
@[simp] lemma doublet_inv (u : Sp1) : doublet u⁻¹ = doublet u := by simp [doublet]

def nodeTrace (k : K) (g : U) (i : Fin 3) : ℝ := doublet (ev (k i) g)

def χS (g : U) : ℝ := doublet (ev (-1) g) * doublet g.2

def χD (k : K) (g : U) : ℝ :=
  χS g * (nodeTrace k g 0 ^ 2 + nodeTrace k g 1 ^ 2 + nodeTrace k g 2 ^ 2 - 2)

def χT (k : K) (g : U) : ℝ :=
  doublet g.2 * (nodeTrace k g 0 * nodeTrace k g 1 * nodeTrace k g 2)

def χM (k : K) (g : U) : ℝ :=
  χT k g + doublet g.2 * 2 * nodeTrace k g 0 * (nodeTrace k g 1 ^ 2 - 1)

def dbl (f : U → ℝ) := f + f

lemma perm (k : K) (σ : Equiv.Perm (Fin 3)) : χT k = χT (k ∘ σ) := by
  ext g
  simp only [χT]
  have := Equiv.prod_comp σ (nodeTrace k g)
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at this
  exact congrArg (doublet g.2 * ·) this.symm

lemma anchor : χT ![-1,0,0] = dbl (dbl χS) := by
  ext
  simp [χT, χS, nodeTrace, dbl]
  ring

lemma exchangeM (k : K) :
    dbl (χM k) + χT ![k 0,0,0] =
      dbl (dbl (χT ![k 0,k 1,k 1])) + dbl (χT k) := by
  ext
  simp [dbl, χM, χT, nodeTrace]
  ring

lemma exchangeD (k : K) :
    χD k + dbl χS =
      χT ![-1,k 0,k 0] + χT ![-1,k 1,k 1] + χT ![-1,k 2,k 2] := by
  ext
  simp [dbl, χD, χS, χT, nodeTrace]
  ring

lemma diagTrace (k : K) (hk : ∀ i, k i = -1) : χM k = χD k := by
  ext
  simp only [χM, χT, χD, χS, nodeTrace, hk]
  ring

/-! Coordinates. -/

def unitVec (u : Sp1) : E4 := E4.quat.symm u

lemma polar (x : E4) : ∃ r : ℝ, ∃ u : Sp1, x = r • unitVec u := by
  by_cases h : E4.quat x = 0
  · exact ⟨0, 1, E4.quat.injective (by simp [h])⟩
  refine ⟨‖E4.quat x‖, Sp1.normalize (E4.quat x), E4.quat.injective ?_⟩
  rw [map_smul, unitVec, E4.quat.apply_symm_apply, Sp1.coe_normalize h,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

@[simp] lemma norm_unitVec (u : Sp1) : ‖unitVec u‖ = 1 := by simp [unitVec]

local notation "tr" => LinearMap.trace ℝ _

lemma tr_E4 (f : Module.End ℝ E4) (p n : Sp1)
    (hf : ∀ x, E4.quat (f x) = (n : ℍ) * E4.quat x * star (p : ℍ)) :
    tr f = doublet p * doublet n := by
  rw [← LinearMap.trace_conj' f E4.quat.toLinearEquiv, tr_quat _ n (star (p : ℍ))]
  · simp [doublet, mul_comm]
  intro q
  change E4.quat (f (E4.quat.symm q)) = _
  rw [hf, E4.quat.apply_symm_apply]

lemma tr_ad (u : Sp1) : tr (Sp1.adL u) = doublet u ^ 2 - 1 := by
  let Q := ImaginaryQuaternion.quat.toLinearMap
  let I := ImaginaryQuaternion.im.toLinearMap
  let re : ℍ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := by simp
      map_smul' := by simp }
  have hf (q : ℍ) :
      (re.smulRight (1 : ℍ) + Q ∘ₗ (Sp1.adL u) ∘ₗ I) q =
        (u : ℍ) * q * star (u : ℍ) := by
    change q.re • 1 + ImaginaryQuaternion.quat (Sp1.adL u (ImaginaryQuaternion.im q)) = _
    rw [Sp1.quat_adL]
    conv_rhs => arg 1; arg 2; rw [show q = q.re • 1 + ImaginaryQuaternion.quat (ImaginaryQuaternion.im q) by ext <;> simp]
    rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, Sp1.mul_star]
  have ht := tr_quat _ _ _ hf
  have hIQ : I ∘ₗ Q = LinearMap.id := LinearMap.ext ImaginaryQuaternion.im_quat
  rw [map_add, LinearMap.trace_smulRight, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, hIQ, LinearMap.comp_id] at ht
  rw [show re 1 = 1 from rfl, Quaternion.re_star] at ht
  rw [eq_sub_iff_add_eq, add_comm, doublet, sq]
  exact ht

end Yamabe.Index.Character

end

end OAI
