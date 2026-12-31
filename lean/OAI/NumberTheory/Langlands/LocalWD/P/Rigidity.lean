module

public import OAI.NumberTheory.Langlands.LocalWD.P.Comparison
public import OAI.NumberTheory.Langlands.LocalWD.Frobenius
public import OAI.NumberTheory.Langlands.RingFacts
import OAI.NumberTheory.Langlands.TensorBase
import OAI.ArithmeticGeometry.Langlands.PeriodInertia
import OAI.NumberTheory.Langlands.StOps
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree

/-!
# Rigidity of semistable comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.P

open Analysis.Langlands ArithmeticGeometry.Langlands Langlands

open Topology Filter Module
open scoped TensorProduct

set_option autoImplicit false

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {K : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {j : ClosureHom ℚ_[p] K}

section Galois

omit [PeriodRings]

variable {L : Type} [NontriviallyNormedField L] [LocalFld L]

omit [IsUltrametricDist K] in
theorem gal_open {f : ClosureHom L K} (hf : Isometry f.base) : IsOpenMap f.galMap := by
  have h := f.base.finite_of_continuous_local hf.continuous
  exact IsOpenEmbedding.isOpenMap
    ⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap h)).isEmbedding,
      f.isOpen_range h⟩

theorem prime_eq (hj : Isometry j.base) : (resChar K).val = p :=
  letI := normedAlgebraOfIsometry _ hj
  resChar_val_eq K p

open Multiplicative in
private theorem discrepancy (hj : Isometry j.base) (w : LocalWeil K) :
    j.galMap (LocalWeil.toGalois K w) * AbsGal.aFrob ℚ_[p] ^ (-adeg w)
      ∈ (periodUnram p).fixingSubgroup := by
  let := normedAlgebraOfIsometry _ hj
  rw [periodUnram.fixingSubgroup_eq, AbsGal.mem_inertia, map_mul,
    AbsGal.degree_galMap _ hj.continuous, map_zpow, AbsGal.degree_aFrob]
  apply toAdd.injective
  rw [toAdd_mul, toAdd_pow, LocalWeil.degree_toGalois, adeg, LocalWeil.deg_eq,
    absResDegree_eq K p]
  simp [mul_comm]

end Galois

theorem gal_tmul (g : Gp p) (a : QpBar p) (x : BSt p) :
    gal p g (a ⊗ₜ[ℚ_[p]] x) = a ⊗ₜ[ℚ_[p]] (g • x) := rfl

theorem phi_tmul (a : QpBar p) (x : BSt p) :
    phi p (a ⊗ₜ[ℚ_[p]] x) = a ⊗ₜ[ℚ_[p]] BSt.phi p x := rfl

theorem phi_zpow_tmul (n : ℤ) (a : QpBar p) (x : BSt p) :
    (phi p ^ n) (a ⊗ₜ[ℚ_[p]] x) = a ⊗ₜ[ℚ_[p]] (BSt.phi p ^ n) x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n h =>
    rw [add_comm]
    simp only [zpow_add, zpow_one, AlgEquiv.mul_apply, h, phi_tmul]
  | pred n h =>
    apply (phi p).injective
    rw [phi_tmul, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
    rw [show - (n:ℤ)-1 = -1 + - (n:ℤ) by omega]
    simpa only [zpow_add, zpow_neg_one, mul_inv_cancel_left] using h

theorem eps_tmul (a : QpBar p) (x : BSt p) :
    eps p (a ⊗ₜ[ℚ_[p]] x) = algebraMap _ _ a * algebraMap _ _ x := rfl

variable (p) in
def galois : Gp p →* (A p ≃ₐ[QpBar p] A p) where
  toFun := gal p
  map_one' := by
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | tmul => rw [gal_tmul, one_smul]; rfl
  map_mul' g g' := by
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | tmul => rw [gal_tmul, mul_smul, AlgEquiv.mul_apply, gal_tmul, gal_tmul]

variable (j) in
abbrev act := (galois p).comp j.galMap.toMonoidHom

variable [PeriodRingFacts]

theorem d_tmul (a : QpBar p) (x : BSt p) :
    d p (a ⊗ₜ[ℚ_[p]] x) = a ⊗ₜ[ℚ_[p]] BSt.N p x := rfl

theorem commute (g : Gp p) : Commute (phi p) (gal p g) := by
  apply AlgEquiv.ext; intro x
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | tmul => simp only [AlgEquiv.mul_apply, phi_tmul, gal_tmul, BSt.smul_phi]

theorem d_phi (x : A p) :
    d p (phi p x) = (p : QpBar p) • phi p (d p x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, h, h', smul_add]
  | tmul =>
    simp only [phi_tmul, d_tmul, BSt.N_phi]
    rw [← nsmul_eq_mul, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]

theorem d_gal (g : Gp p) (x : A p) :
    d p (gal p g x) = gal p g (d p x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul => simp only [gal_tmul, d_tmul, BSt.smul_N]

omit [PeriodRingFacts] [IsUltrametricDist K] in
theorem smooth_iff (hj : Isometry j.base) (x : A p) :
    Smooth (act j) x ↔ Smooth (galois p) x := by
  change (∀ᶠ g in map j.galMap (𝓝 1), galois p g x = x) ↔ _
  rw [(gal_open hj).map_nhds_eq j.galMap.continuous.continuousAt,
    map_one]
  rfl

open Langlands.TensorBase in
theorem smooth_induction {P : A p → Prop} (x) (hx : Smooth (galois p) x)
    (zero : P 0)
    (unram : ∀ (a : QpBar p) y, P (a ⊗ₜ[ℚ_[p]] BSt.unram p y))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨s,h⟩ := (eventually_sum_coeff (Free.chooseBasis _ _) x).exists
  rw [← h]
  apply Finset.sum_induction _ _ add zero
  have hs (L : Dual ℚ_[p] (QpBar p)) :
      ∃ y, BSt.unram p y = coeff L x := by
    apply BSt.smooth
    filter_upwards [hx] with g hg
    have hc := coeff_naturality L
      (MulSemiringAction.toAlgEquiv ℚ_[p] (BSt p) g).toLinearMap x
    change coeff L (galois p g x) = _ at hc
    rw [hg] at hc
    exact hc.symm
  intro i _
  obtain ⟨y,hy⟩ := hs ((Free.chooseBasis _ _).coord i)
  exact hy ▸ unram _ y

theorem rigid (hj : Isometry j.base) : Rigid j := by
  intro x hx
  apply smooth_induction x ((smooth_iff hj _).mp hx)
  · exact ⟨map_zero _, fun _ => map_zero _, 0, by simp⟩
  · intro a y
    refine ⟨?_, fun w => ?_, a * y, ?_⟩
    · simp [d_tmul, BSt.N_unram]
    · rw [ws, AlgEquiv.mul_apply, phi_zpow_tmul,
        BSt.phi_zpow_unram (periodUnram.isFrob_aFrob p), gal_tmul,
        ← mul_smul, BSt.smul_unram]
      congr 2
      apply Subtype.ext
      rw [periodUnram.coe_restrict]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (discrepancy hj w) y y.prop
    · rw [eps_tmul, BSt.map_unram, map_mul]
  · rintro x y ⟨hx, hx', a, ha⟩ ⟨hy, hy', b, hb⟩
    refine ⟨by rw [map_add, hx, hy, add_zero], fun w => by rw [map_add, hx', hy'],
      a + b, by rw [map_add, ha, hb, map_add]⟩

end OAI.NumberTheory.Langlands.LocalWD.P
