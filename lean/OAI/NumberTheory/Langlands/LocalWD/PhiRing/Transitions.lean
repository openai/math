module

public import OAI.NumberTheory.Langlands.LocalWD.Frobenius
import OAI.NumberTheory.Langlands.WDOps

/-!
# Specializing a semistable basis

Transition matrices, and WD pair at a component of the constants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.PhiRing

open Filter Topology LocalWeil WeilDegree Module

set_option autoImplicit false

variable {k K S L : Type} [Field k]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [CommRing S] [Algebra k S] [Field L] [Algebra k L]

variable {m n : Type} [Fintype m] [DecidableEq m]
  {X : FRep k (AbsGal K)}
  (C : PhiRing k K S L) (b : Basis m k X)

variable (S) in
def rep (g) := mat S b b (X.ρ g)

section
omit [LocalFld K] [IsUltrametricDist K]

theorem rep_one : rep S b 1 = 1 := by
  rw [rep, map_one]; exact mat_id b

theorem rep_mul (g h) : rep S b (g * h) = rep S b g * rep S b h := by
  rw [rep, map_mul]
  exact mat_comp ..

theorem map_rep (ψ : S ≃ₐ[k] S) (g) : (rep S b g).map ψ = rep S b g :=
  map_mat ψ.toAlgHom _

end

def act (g : AbsGal K) (Y : Matrix m n S) := rep S b g * Y.map (C.t g)
def weil (w : LocalWeil K) (Y : Matrix m n S) :=
  rep S b (toGalois K w) * Y.map (C.s w)
def IsPeriod (Y : Matrix m n S) := ∀ᶠ g in 𝓝 1, C.act b g Y = Y

structure IsBasis (Y : Matrix m m S) : Prop where
  unit : IsUnit Y
  period : C.IsPeriod b Y

variable (U : Matrix m n S)

theorem act_one : C.act b 1 U = U := by
  rw [act, rep_one, Matrix.one_mul, map_one]
  rfl

theorem act_mul (g h) : C.act b (g * h) U = C.act b g (C.act b h U) := by
  unfold act
  rw [rep_mul, map_mul, Matrix.map_mul, map_rep, map_map, Matrix.mul_assoc]

theorem weil_one : C.weil b 1 U = U := by
  rw [weil, map_one, rep_one, Matrix.one_mul, C.s_one]
  rfl

theorem weil_mul (w v) : C.weil b (w * v) U = C.weil b w (C.weil b v U) := by
  unfold weil
  rw [map_mul, rep_mul, C.s_mul, Matrix.map_mul, map_rep, map_map, Matrix.mul_assoc]

theorem weil_phi (w) : C.weil b w (U.map C.φ) = (C.weil b w U).map C.φ := by
  unfold weil
  rw [Matrix.map_mul, map_map, map_map, map_rep, (C.commute_s _).eq]

theorem act_eq (w : LocalWeil K) :
    C.act b (toGalois K w) U = (C.weil b w U).map ⇑(C.φ ^ weight w) := by
  rw [act, weil, Matrix.map_mul, map_rep, map_map, s_phi]

theorem act_phi (g) (i : ℤ) :
    C.act b g (U.map ⇑(C.φ ^ i)) = (C.act b g U).map ⇑(C.φ ^ i) := by
  unfold act
  rw [Matrix.map_mul, map_rep, map_map, map_map, ((C.commute g).zpow_left i).eq]

variable {C b U}

namespace IsPeriod

variable (h : C.IsPeriod b U)
include h

theorem phi_zpow (i : ℤ) : C.IsPeriod b (U.map ⇑(C.φ ^ i)) := by
  filter_upwards [h] with g hg
  rw [act_phi, hg]

theorem gal (g) : C.IsPeriod b (C.act b g U) := by
  have ha : Tendsto (fun x => g⁻¹ * x * g) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun x => g⁻¹ * x * g) := by fun_prop
    simpa using hc.tendsto 1
  filter_upwards [ha.eventually h] with x hx
  nth_rw 2 [← hx]
  rw [← act_mul, ← act_mul]
  group

theorem weil' (w) : C.IsPeriod b (C.weil b w U) := by
  have hw := (h.gal (toGalois K w)).phi_zpow (- weight w)
  rw [act_eq, map_map, zpow_neg, inv_mul_cancel] at hw
  exact hw

theorem diff : C.IsPeriod b (U.map C.d) := by
  filter_upwards [h] with g hg
  nth_rw 2 [← hg]
  simp only [act, rep, deriv_mul, deriv_mat, Matrix.zero_mul, zero_add]
  congr 1
  exact Matrix.ext fun i j => (C.d_t _ _).symm

end IsPeriod

theorem act_mul_right (Y : Matrix m m S) (g) :
    C.act b g (Y * U) = C.act b g Y * U.map (C.t g) := by
  rw [act, Matrix.map_mul, ← Matrix.mul_assoc]; rfl

theorem weil_mul_right (Y : Matrix m m S) (h : C.Sm U) (w) :
    C.weil b w (Y * U) = C.weil b w Y * U := by
  rw [weil, Matrix.map_mul, (C.sm_rigid h).2.1, ← Matrix.mul_assoc]; rfl

namespace IsBasis

variable {Y : Matrix m m S} (h : C.IsBasis b Y)
include h

theorem cancel {V : Matrix m n S} (e : Y * U = Y * V) : U = V := by
  rw [← Matrix.one_mul U, ← inv_mul h.unit, Matrix.mul_assoc, e,
    ← Matrix.mul_assoc, inv_mul h.unit, Matrix.one_mul]

theorem mul_inv_cancel : Y * (Y⁻¹ * U) = U := by
  rw [← Matrix.mul_assoc, mul_inv h.unit, Matrix.one_mul]

theorem sm_of_period (hu : C.IsPeriod b (Y * U)) : C.Sm U := by
  filter_upwards [h.period, hu] with g hg hu
  apply h.cancel
  rwa [act_mul_right, hg] at hu

theorem mul {Z} (hs : C.Sm Z) (hu : IsUnit Z) : C.IsBasis b (Y * Z) := by
  refine ⟨h.unit.mul hu, ?_⟩
  filter_upwards [h.period, hs] with g hg hz
  rw [act_mul_right, hg, hz]

def T (_h : C.IsBasis b Y) (w : LocalWeil K) := Y⁻¹ * C.weil b w Y

def N (_h : C.IsBasis b Y) := Y⁻¹ * Y.map C.d

theorem mul_T (w) : Y * h.T w = C.weil b w Y := h.mul_inv_cancel
theorem mul_N : Y * h.N = Y.map C.d := h.mul_inv_cancel

theorem sm_T (w) : C.Sm (h.T w) :=
  h.sm_of_period (by rw [mul_T]; exact h.period.weil' w)

theorem sm_N : C.Sm h.N :=
  h.sm_of_period (by rw [mul_N]; exact h.period.diff)

theorem T_mul (w v) : h.T (w * v) = h.T w * h.T v := by
  apply h.cancel
  rw [← Matrix.mul_assoc, mul_T, weil_mul, ← h.mul_T v, weil_mul_right _ (h.sm_T v), mul_T]

theorem T_one : h.T 1 = 1 := h.cancel (by rw [mul_T, weil_one, Matrix.mul_one])

theorem T_open : ∀ᶠ w in 𝓝 1, h.T w = 1 := by
  have hw : Tendsto (toGalois K) (𝓝 1) (𝓝 1) := by
    simpa using (toGalois K).continuous.tendsto 1
  filter_upwards [hw.eventually h.period,
    (isOpen_inertia (LocalWeil K)).mem_nhds (inertia _).one_mem] with w he hw
  have hw0 : deg w = 0 := hw
  rw [act_eq, weight, hw0, zero_mul, zpow_zero] at he
  exact h.cancel (by rw [mul_T, Matrix.mul_one]; exact he)

theorem relation [CharZero k] (w) :
    h.T w * h.N = (q (LocalWeil K) : k) ^ deg w • (h.N * h.T w) := by
  apply h.cancel
  rw [← Matrix.mul_assoc, mul_T, ← weil_mul_right Y h.sm_N, mul_N]
  have he : Y * (h.N * h.T w) = (C.weil b w Y).map C.d := by
    rw [← h.mul_T, deriv_mul, (C.sm_rigid (h.sm_T w)).1, Matrix.mul_zero, add_zero,
      ← Matrix.mul_assoc, mul_N]
  rw [Matrix.mul_smul, he, weil, weil, deriv_mul, rep, deriv_mat, Matrix.zero_mul, zero_add,
    ← Matrix.mul_smul]
  congr 1
  exact Matrix.ext fun i j => C.d_s w _

variable [CharZero k]

structure Specializes (hb : C.IsBasis b Y)
    {D : WD k (LocalWeil K)} (c : Basis m k D) : Prop where
  eps_T (w) : (hb.T w).map C.eps = mat L c c (D.r.ρ w)
  eps_N : hb.N.map C.eps = mat L c c D.N

theorem exists_specializes :
    ∃ (D : WD k (LocalWeil K)) (c : Basis m k D), h.Specializes c := by
  choose r er using fun w => exists_mat (b := b) (c := b)
    ((h.T w).map C.eps) (C.sm_rigid (h.sm_T w)).2.2
  obtain ⟨N, eN⟩ := exists_mat (b := b) (c := b)
    (h.N.map C.eps) (C.sm_rigid h.sm_N).2.2
  have mul (f g : End k X) : mat L b b (f * g) = _ := mat_comp b f g
  have one : mat L b b 1 = 1 := mat_id b
  let ρ : Representation k (LocalWeil K) X := {
    toFun := r
    map_one' := mat_injective (by rw [er, h.T_one, map_one_mat, one])
    map_mul' w v := mat_injective (by rw [er, h.T_mul, Matrix.map_mul, mul, er, er]) }
  let V : FRep k (LocalWeil K) := FRep.of ρ
  have hopen : V.OpenKer := by
    apply FRep.openKer_iff_eventually.mpr
    filter_upwards [h.T_open] with w hw
    change r w = 1
    apply mat_injective (R := L) (b := b) (c := b)
    rw [er, hw, map_one_mat, one]
  have e (w) : r w * N = (q (LocalWeil K) : k) ^ deg w • (N * r w) := by
    apply mat_injective (R := L) (b := b) (c := b)
    rw [map_smul, mul, mul, er, eN, ← Matrix.map_mul, relation, ← Matrix.map_mul]
    exact Matrix.ext fun i j => map_smul C.eps _ _
  let D := WD.of V hopen N fun w => DFunLike.congr_fun (e w)
  exact ⟨D, b, fun w => (er w).symm, eN.symm⟩

variable {Y' : Matrix m m S} {D : WD k (LocalWeil K)} {c : Basis m k D}

theorem Specializes.change (h' : C.IsBasis b Y') (hs : h.Specializes c)
    (he : Y'.map C.eps = Y.map C.eps) : h'.Specializes c := by
  let Z := Y⁻¹ * Y'
  have hz : Y * Z = Y' := h.mul_inv_cancel
  have hzs : C.Sm Z := h.sm_of_period (hz.symm ▸ h'.period)
  have hez : Z.map C.eps = 1 := by
    rw [show Z = Y⁻¹ * Y' from rfl, Matrix.map_mul, he, ← Matrix.map_mul,
      inv_mul h.unit, map_one_mat]
  have step {M M' : Matrix m m S} (hm : Y' * M' = Y * M * Z) :
      M'.map C.eps = M.map C.eps := by
    apply (unit_map h'.unit C.eps).mul_left_cancel
    rw [← Matrix.map_mul, hm, Matrix.map_mul, hez, Matrix.mul_one, Matrix.map_mul, he]
  constructor
  · intro w
    rw [← hs.eps_T]
    apply step
    rw [mul_T, mul_T, ← weil_mul_right Y hzs, hz]
  · rw [← hs.eps_N]
    apply step
    rw [mul_N, mul_N, ← hz, deriv_mul, (C.sm_rigid hzs).1, Matrix.mul_zero, add_zero]

end IsBasis
end OAI.NumberTheory.Langlands.LocalWD.PhiRing
