module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Scales
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]

local notation "B" => M →ₗ[F p] F p

variable (D : Dust p M)

local notation "V" => B →ₗ[F p] kL p

def op (g : G p) : Module.End (kL p) V where
  toFun v := v.comp (D.wind g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gem (n : ℕ) := (D.op (tau p)).eigenspace (D.L.lamp ^ n)
def cost (n : ℕ) := finrank (kL p) (D.gem n)

variable {n : ℕ} {v : (M →ₗ[F p] F p) →ₗ[F p] kL p}

lemma mem_gem :
    v ∈ D.gem n ↔ ∀ b : B, v (D.wind (tau p) b) = D.L.lamp ^ n * v b :=
  Module.End.mem_eigenspace_iff.trans DFunLike.ext_iff

lemma scales_gem (h : D.Scales (D.L.blow n) v) : v ∈ D.gem n := by
  refine D.mem_gem.mpr (fun b => ?_)
  rw [h, Loop.blow, (air_eq_one p).mpr (tau_mem p)]
  rfl

lemma scales_frob (h : D.Scales (D.L.blow n) v) (b : B) :
    v (D.wind (frob p) b) = hue p (frob p) D.L.q ^ n * frobenius (kL p) p (v b) := by
  rw [h, Loop.blow, (air_eq_drift p).mpr (froben_frob p), drift_apply, frobenius_def]

lemma thin_gem [Finite M] (n : ℕ) :
    Thin p (D.cost n) (Subtype (D.Scales (D.L.blow n))) := by
  let X := Subtype (D.Scales (D.L.blow n))
  let v (x : X) : D.gem n := ⟨x.val,D.scales_gem x.property⟩
  refine thin_descent («V» := D.gem n) v (fun _ _ h => Subtype.ext (congrArg (D.gem n).subtype h)) ?_
  intro ι _ a s x hx
  replace hx := congrArg (D.gem n).subtype hx
  apply (D.gem n).subtype_injective
  rw [map_sum] at hx ⊢
  simp only [map_smul, v, Submodule.subtype_apply] at hx ⊢
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := D.wind_surj (frob p) b

  replace hx := DFunLike.congr_fun hx b
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hx ⊢
  rw [D.scales_frob x.property, ← hx, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [D.scales_frob (a i).property, map_mul, frobenius_def _ (s i), mul_left_comm]

lemma pay_gem [Finite M] {m} (hn : ¬(p : ℕ) ∣ n)
    (hm : Thin p m (Subtype (D.Layer (D.L.Depth (n+1))))) :
    Thin p (D.cost n + m) (Subtype (D.Layer (D.L.Depth n))) :=
  D.pay (D.L.exit hn) (D.thin_gem n) hm

lemma gem_iter (hv : v ∈ D.gem n) (m : ℕ) (b : B) :
    v (D.wind (tau p ^ m) b) = (D.L.lamp ^ n) ^ m * v b := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, wind_one]
  | succ m ih =>
    rw [pow_succ', wind_mul, D.mem_gem.mp hv, ih, pow_succ', mul_assoc]

lemma gem_frob (hv : v ∈ D.gem n) :
    D.op (frob p) v ∈ D.gem (n * p) := by
  refine D.mem_gem.mpr (fun b => ?_)
  change v (D.wind (frob p) (D.wind (tau p) b)) = _
  rw [← wind_mul, frob_mul_tau, wind_mul, D.gem_iter hv,pow_mul]
  rfl

lemma op_inj (g) : Injective (D.op g) := by
  intro v w h
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := D.wind_surj g b
  exact DFunLike.congr_fun h b

lemma cost_frob [Finite M] (n : ℕ) : D.cost n ≤ D.cost (n*p) := by
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (D.op (frob p)).restrict (fun _ => D.gem_frob (n := n))) ?_
  intro v w h
  exact Subtype.ext (D.op_inj (frob p) (congrArg Subtype.val h))

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
