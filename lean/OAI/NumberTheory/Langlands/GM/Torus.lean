module

public import OAI.NumberTheory.Langlands.GM.Cartan
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The torus as the dual of the weight lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


abbrev Tor : Type := AddChar (Weight G) ℂ

variable {G}

def expTor (z : Ht G) : Tor G where
  toFun w := Complex.exp (z w)
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := by rw [map_add, Complex.exp_add]

lemma expTor_apply (z : Ht G) (w) : expTor z w = Complex.exp (z w) := rfl
lemma expTor_add (z y : Ht G) : expTor (z+y) = expTor z * expTor y := by
  ext; simp [expTor_apply, Complex.exp_add, AddChar.mul_apply]

lemma ac_sum {X B : Type*} [AddCommMonoid X] (t : AddChar X ℂ)
    (s : Finset B) (x : B → X) : t (∑ i ∈ s, x i) = ∏ i ∈ s, t (x i) := by
  classical
  induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]

lemma tor_ne (t : Tor G) (w) : t w ≠ 0 := (t.val_isUnit _).ne_zero

lemma tor_ext_eps {t u : Tor G} (h : ∀ i, t (eps G i) = u (eps G i)) : t = u := by
  ext w
  obtain ⟨m,rfl⟩ := wtInt_surjective G w
  simp only [wtInt_sum, ac_sum, AddChar.map_zsmul_eq_zpow, h]

lemma expTor_surjective : Function.Surjective (expTor (G := G)) := by
  intro t
  let b := Module.finBasis ℤ (Weight G)
  let z : Ht G := (b.constr ℤ (fun i => Complex.log (t (b i)))).toAddMonoidHom
  have hh : ∀ i, expTor z (b i) = t (b i) := by
    intro i
    simp [expTor_apply, z, Complex.exp_log (tor_ne _ _)]
  refine ⟨z, AddChar.ext _ _ fun w => ?_⟩
  rw [← b.sum_repr w]
  simp only [ac_sum, AddChar.map_zsmul_eq_zpow, hh]

lemma wt_ext_tor {w v : Weight G} (h : ∀ t : Tor G, t w = t v) : w = v := by
  apply wt_ext_ht
  intro z
  by_contra hn
  have h' := h (expTor ((z w - z v)⁻¹ • z))
  simp only [expTor_apply, AddMonoidHom.smul_apply, smul_eq_mul] at h'
  have : Complex.exp 1 = 1 := by
    conv => lhs; rw [← inv_mul_cancel₀ (sub_ne_zero.mpr hn), mul_sub, Complex.exp_sub, h']
    exact div_self (Complex.exp_ne_zero _)
  have : Real.exp 1 = 1 := Complex.ofReal_injective (by simpa using this)
  simp at this

lemma wt_indep : LinearIndependent ℂ (fun w => fun t : Tor G => t w) := by
  let f (w : Weight G) : Tor G →* ℂ := ⟨⟨fun t => t w,rfl⟩,fun _ _ => rfl⟩
  exact (linearIndependent_monoidHom _ _).comp f (fun _ _ h =>
    wt_ext_tor (fun t => DFunLike.congr_fun h t))

def torPoint : Tor G →* Aˣ :=
  MonoidHom.toHomUnits {
    toFun := fun t => diagonal (fun i => t (eps G i))
    map_one' := diagonal_one
    map_mul' := fun _ _ => (diagonal_mul_diagonal ..).symm }

lemma val_torPoint (t : Tor G) :
    (torPoint t).val = diagonal (fun i => t (eps G i)) := rfl

lemma torPoint_injective : Function.Injective (torPoint (G := G)) := by
  intro t t' h
  refine tor_ext_eps fun i => ?_
  simpa [val_torPoint] using
    congrArg (fun g : Aˣ => g.val i i) h

lemma exp_diag_c (d : ι → ℂ) :
    NormedSpace.exp (diagonal d) = diagonal (fun i => Complex.exp (d i)) := by
  rw [exp_diagonal, Complex.exp_eq_exp_ℂ]
  exact congrArg diagonal (funext (Pi.coe_exp d))

lemma torPoint_exp (z : Ht G) : torPoint (expTor z) = uexp (dHt z) := by
  apply Units.ext
  rw [val_torPoint, val_uexp, dHt_eq, exp_diag_c]
  rfl

lemma HasCut.tor_mem (h : HasCut G) (t : Tor G) : torPoint t ∈ G := by
  obtain ⟨z,rfl⟩ := expTor_surjective t
  rw [torPoint_exp]
  exact (h.tangent_ht z).uexp_mem

lemma Shape.act_tor (s : Shape ι J) (t : Tor G) :
    s.act (torPoint t) = diagonal (fun j => t (s.grade G j)) := by
  obtain ⟨z,rfl⟩ := expTor_surjective t
  rw [torPoint_exp, s.act_uexp, s.da_dHt, exp_diag_c]
  rfl
