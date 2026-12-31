module

public import OAI.NumberTheory.Langlands.LocalWD.P.Rigidity
import OAI.NumberTheory.Langlands.TensorBase
import OAI.ArithmeticGeometry.Langlands.PeriodInertia
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.Lagrange

/-!
# Smooth functions and Frobenius
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.P

open ArithmeticGeometry.Langlands

open Topology Filter Module
open scoped TensorProduct

set_option autoImplicit false

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {K : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {j : ClosureHom ℚ_[p] K}

variable [PeriodRingFacts]

open Algebra.TensorProduct

variable (p) in
private def realize : periodUnram p ⊗[ℚ_[p]] QpBar p →ₐ[ℚ_[p]] A p :=
  lift (includeRight.comp (BSt.unram p)) includeLeft (fun _ _ => .all ..)

private theorem realize_tmul (x) (a) :
    realize p (x ⊗ₜ[ℚ_[p]] a) = a ⊗ₜ[ℚ_[p]] BSt.unram p x := by
  simp [realize, tmul_mul_tmul]

private theorem lift_unram {x} (hx : Smooth (galois p) x) : ∃ y, realize p y = x := by
  apply smooth_induction x hx
  · exact ⟨_, map_zero _⟩
  · exact fun a y => ⟨_, realize_tmul y a⟩
  · rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact ⟨_, map_add ..⟩

variable (p) in
private def null : Submodule (periodUnram p) (periodUnram p ⊗[ℚ_[p]] QpBar p) where
  carrier := {x | ∀ n : ℕ, eps p ((phi p ^ n) (realize p x)) = 0}
  zero_mem' := fun n => by simp
  add_mem' hx hy n := by rw [map_add, map_add, map_add, hx n, hy n, add_zero]
  smul_mem' a x hx n := by
    rw [Algebra.smul_def a x, map_mul, map_mul, map_mul, hx n, mul_zero]

variable (p) in
private theorem null_eq : null p = ⊥ := by
  let σ := (periodUnram.restrict (AbsGal.aFrob ℚ_[p])).toAlgHom
  have hf := periodUnram.isFrob_aFrob p
  let f := σ.toLinearMap.rTensor (QpBar p)
  have h (x) : realize p (f x) = phi p (realize p x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      rw [LinearMap.rTensor_tmul, realize_tmul, realize_tmul, phi_tmul,
        BSt.phi_unram hf, BSt.smul_unram]
      rfl
  apply le_bot_iff.mp
  rw [← Submodule.baseChange_bot]
  apply TensorBase.descends (fun _ : Unit => σ)
  · intro x hx
    obtain ⟨c,hc⟩ := BCris.constants (BCris.unram p x)
      (by rw [BCris.phi_unram hf, BCris.smul_unram]; exact congrArg _ (hx ()))
      (by rw [BCris.map_unram, IsScalarTower.algebraMap_apply _ (BdRPlus p)]; exact ⟨_, rfl⟩)
    exact ⟨c, (BCris.unram p).injective (((BCris.unram p).commutes _).trans hc)⟩
  · intro _ x hx n
    rw [h, ← AlgEquiv.mul_apply, ← pow_succ]
    exact hx _
  · intro a ha
    have he := ha 0
    simpa [realize_tmul, eps_tmul] using he

private theorem smooth_ext {x y}
    (hx : Smooth (galois p) x) (hy : Smooth (galois p) y)
    (h : ∀ n : ℕ, eps p ((phi p ^ n) x) = eps p ((phi p ^ n) y)) : x = y := by
  obtain ⟨x, rfl⟩ := lift_unram hx
  obtain ⟨y, rfl⟩ := lift_unram hy
  have hxy : x - y ∈ null p := fun n => by rw [map_sub, map_sub, map_sub, h, sub_self]
  rw [null_eq, Submodule.mem_bot, sub_eq_zero] at hxy
  rw [hxy]

private theorem smooth_unram (y : periodUnram p) :
    Smooth (galois p) (1 ⊗ₜ[ℚ_[p]] BSt.unram p y) := by
  have h : ∀ᶠ g : Gp p in 𝓝 1, g y = y :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (y : QpBar p)).mem_nhds
      (Subgroup.one_mem _)
  filter_upwards [h] with g hg
  have he : periodUnram.restrict g y = y := Subtype.ext (by simpa using hg)
  change gal p g _ = _
  rw [gal_tmul, BSt.smul_unram, he]

private theorem orbit {m : ℕ} (hm : 0 < m) :
    ∃ (x : A p) (v : ℕ → QpBar p),
      Smooth (galois p) x ∧ Function.Periodic v m ∧
      Set.InjOn v (Finset.range m) ∧
      ∀ n, eps p ((phi p ^ n) x) = algebraMap _ _ (v n) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let d := p^m - 1
  have he : p^m = d+1 := (Nat.sub_add_cancel (one_le_pow₀ hp.le)).symm
  have : NeZero d := ⟨(Nat.sub_pos_of_lt (one_lt_pow₀ hp hm.ne')).ne'⟩
  have hc : p.Coprime d :=
    Nat.Coprime.of_dvd_left (dvd_pow_self p hm.ne')
      ((Nat.coprime_self_sub_right (one_le_pow₀ hp.le)).mpr (by simp))
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (QpBar p) d
  let y : periodUnram p := ⟨z,periodUnram.mem p hc hz.pow_eq_one⟩
  let x : A p := 1 ⊗ₜ[ℚ_[p]] BSt.unram p y
  have hφ : phi p x = x ^ p := by
    have h : y^d = 1 := Subtype.ext hz.pow_eq_one
    rw [phi_tmul, ← BSt.cris_unram, BSt.phi_cris, BCris.phi_root y hc h]
    simp [x, BSt.cris_unram, tmul_pow]
  refine ⟨x, fun n => z ^ p ^ n, smooth_unram y, fun n => ?_, ?_, fun n => ?_⟩
  · beta_reduce
    rw [add_comm, pow_add, pow_mul, he, pow_succ, hz.pow_eq_one, one_mul]
  · intro i hi j hj h
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have lt i (hi : i < m) : p^i - 1 < d := by
      have := pow_lt_pow_right₀ hp hi
      have : 0 < p^i := one_le_pow₀ hp.le
      omega
    have heq := hz.pow_inj (lt i hi) (lt j hj)
      (by
        apply mul_right_cancel₀ (hz.ne_zero (NeZero.ne _))
        rwa [← pow_succ, ← pow_succ,
          Nat.sub_add_cancel (one_le_pow₀ hp.le), Nat.sub_add_cancel (one_le_pow₀ hp.le)])
    exact (pow_right_strictMono₀ hp).injective
      (by have : 1 ≤ p^i := one_le_pow₀ hp.le; have : 1 ≤ p^j := one_le_pow₀ hp.le; omega)
  · beta_reduce
    induction n with
    | zero => simp [x, eps_tmul, BSt.map_unram, y]
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hφ, map_pow, map_pow, ih, ← map_pow,
        pow_succ, pow_mul]

open Polynomial in
@[expose] def model (hj : Isometry j.base) : PhiRing (QpBar p) K (A p) (BdR p) where
  t := act j
  φ := phi p
  d := d p
  eps := eps p
  commute g := commute _
  d_phi x := by rw [prime_eq hj, d_phi]
  d_t g x := d_gal _ _
  rigid _ := rigid hj _
  ext hx hy := by exact smooth_ext ((smooth_iff hj _).mp hx) ((smooth_iff hj _).mp hy)
  onto f {m} hm hf := by
    obtain ⟨x,v,hx,hp,hi,he⟩ := orbit (p := p) hm
    let g := Lagrange.interpolate (Finset.range m) v f
    refine ⟨aeval x g, (smooth_iff hj _).mpr ?_, fun n => ?_⟩
    · filter_upwards [hx] with σ h
      rw [← aeval_algHom_apply, h]
    · rw [← aeval_algHom_apply, ← aeval_algHom_apply, he, aeval_algebraMap_apply,
        ← hp.map_mod_nat n, ← hf.map_mod_nat n]
      congr 1
      exact Lagrange.eval_interpolate_at_node f hi
          (Finset.mem_range.mpr (Nat.mod_lt n hm))

end OAI.NumberTheory.Langlands.LocalWD.P
