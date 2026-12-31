module

public import OAI.NumberTheory.Langlands.LocalWD.PhiRing.Transitions
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Uniformizing Frobenius

After specializing to a WD pair using an arbitrary semistable basis,
fix a (matrix) root F of a positive-degree Frobenius. Produce a new
basis lifting that specialization, with φ matrix F⁻¹. If the root
commutes with a Weil operator, the basis realizes it uniformly; and if
it is compatible with monodromy, the basis realizes that uniformly.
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

variable {C b} {Y : Matrix m m S} {U V : Matrix m n S}

theorem IsPeriod.mul (h : C.IsPeriod b Y) (hs : C.Sm U) : C.IsPeriod b (Y * U) := by
  filter_upwards [h, hs] with g hg hg'
  rw [act_mul_right, hg, hg']

namespace IsBasis

variable (h : C.IsBasis b Y)
include h

theorem sm_inv_mul (hu : C.IsPeriod b U) : C.Sm (Y⁻¹ * U) :=
  h.sm_of_period (by rw [h.mul_inv_cancel]; exact hu)

theorem period_ext (hu : C.IsPeriod b U) (hv : C.IsPeriod b V)
    (e : ∀ i : ℕ, (U.map ⇑(C.φ ^ i)).map C.eps = (V.map ⇑(C.φ ^ i)).map C.eps) :
    U = V := by
  have h' := C.sm_ext (h.sm_inv_mul hu) (h.sm_inv_mul hv) fun i => by
    simp only [Matrix.map_mul, e i]
  rw [← h.mul_inv_cancel (U := U), h', h.mul_inv_cancel]

theorem phi_zpow (i : ℤ) : C.IsBasis b (Y.map ⇑(C.φ ^ i)) :=
  ⟨unit_map h.unit _, h.period.phi_zpow _⟩

theorem phi_pow (i : ℕ) : C.IsBasis b (Y.map ⇑(C.φ ^ i)) :=
  zpow_natCast C.φ i ▸ h.phi_zpow i

theorem strip
    {a : ℕ} (ha : 0 < a)
    (σ : LocalWeil K) (hd : weight σ = a) (hg : C.act b (toGalois K σ) Y = Y)
    {A : Matrix m m S} (hu : IsUnit A) (hs : C.Sm A) (hf : A.map C.φ = A)
    (he : (h.T σ).map C.eps = (A ^ a).map C.eps) :
    ∃ B, C.IsBasis b B ∧ B.map C.eps = Y.map C.eps ∧ B.map C.φ * A = B := by
  let Yi (i : ℕ) := Y.map ⇑(C.φ ^ i)
  have hYi i : C.IsBasis b (Yi i) := h.phi_pow i
  let Z (i : ℕ) := (Yi i)⁻¹ * Y * (A ^ i)⁻¹
  have Ez (i : ℕ) : Yi i * Z i * A ^ i = Y := by
    dsimp only [Z]
    rw [← mul_assoc, (hYi i).mul_inv_cancel, mul_assoc,
      inv_mul (hu.pow i), mul_one]
  have sa (i : ℕ) : C.Sm (A ^ i) := by
    induction i with
    | zero => rw [pow_zero]; exact C.sm_one
    | succ i hi => rw [pow_succ]; exact C.sm_mul hi hs
  have sz i : C.Sm (Z i) :=
    C.sm_mul ((hYi i).sm_inv_mul h.period) (C.sm_inv (hu.pow _) (sa _))
  have uz i : IsUnit (Z i) := ((unit_inv (hYi i).unit).mul h.unit).mul (unit_inv (hu.pow i))
  have hz (i) : (Z (i+a)).map C.eps = (Z i).map C.eps := by
    have hy : C.weil b σ (Yi (i+a)) = Yi i := by
      have hh : C.act b (toGalois K σ) (Yi i) = Yi i := by
        unfold Yi
        rw [← zpow_natCast, act_phi, hg]
      rw [act_eq, hd, zpow_natCast, weil, Matrix.map_mul, map_rep, map_map,
        ((C.commute_s _).pow_left _).eq] at hh
      unfold Yi at *
      rw [weil, add_comm, pow_add, ← map_map, map_map _ _ (C.s σ)]
      exact hh
    have hey := congrArg (C.weil b σ) (Ez (i+a))
    rw [weil_mul_right _ (sa _), weil_mul_right _ (sz _), hy, ← h.mul_T] at hey
    apply (unit_map (hYi i).unit C.eps).mul_left_cancel
    apply (unit_map (hu.pow (i+a)) C.eps).mul_right_cancel
    simp only [← Matrix.map_mul]
    rw [hey, pow_add, ← mul_assoc, Ez, Matrix.map_mul, he, Matrix.map_mul]
  obtain ⟨U, u, s, e⟩ := C.unit_lift Z sz uz ha hz
  let B := Y * U
  have hb : C.IsBasis b B := h.mul s u
  have hm (i : ℕ) : (B.map ⇑(C.φ ^ i) * A ^ i).map C.eps = Y.map C.eps := by
    unfold B
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, e i, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (·.map C.eps) (Ez i)
  refine ⟨B, hb, ?_, ?_⟩
  · specialize hm 0; rw [pow_zero, pow_zero, mul_one] at hm; exact hm
  · apply h.period_ext ((show C.IsPeriod b (B.map C.φ) from
      by simpa only [pow_one] using (hb.phi_pow 1).period).mul hs) hb.period
    intro i
    have Ea : A.map ⇑(C.φ ^ i) = A := by
      induction i with
      | zero => rw [pow_zero]; rfl
      | succ i ih => rw [pow_succ, ← map_map, hf, ih]
    apply (unit_map (hu.pow i) C.eps).mul_right_cancel
    rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := C.φ ^ i), Ea, map_map,
      ← pow_succ, mul_assoc, ← pow_succ', hm, hm]

variable {A : Matrix m m S} (hs : C.Sm A) (hb : Y.map C.φ * A = Y)
include hs hb

theorem phi_T (w) : (h.T w).map C.φ * A = A * h.T w := by
  apply (unit_map h.unit C.φ).mul_left_cancel
  rw [← mul_assoc, ← Matrix.map_mul, mul_T, ← weil_phi, ← weil_mul_right _ hs,
    ← mul_assoc, hb, mul_T]

theorem phi_N :
    ((resChar K).val : k) • (h.N.map C.φ * A) = A * h.N := by
  apply (unit_map h.unit C.φ).mul_left_cancel
  rw [Matrix.mul_smul, ← mul_assoc, ← Matrix.map_mul, mul_N, ← mul_assoc,
    hb, mul_N, ← Matrix.smul_mul]
  have e : (Y.map C.φ).map C.d = ((resChar K).val : k) • (Y.map C.d).map C.φ :=
    Matrix.ext fun i j => C.d_phi _
  nth_rw 2 [← hb]
  rw [deriv_mul, (C.sm_rigid hs).1, Matrix.mul_zero, add_zero, e]

end IsBasis

omit [DecidableEq m] in
theorem sm_unique [Fintype n] [DecidableEq n]
    {A : Matrix m m S} {D : Matrix n n S} (h : IsUnit D)
    (hu : C.Sm U) (hv : C.Sm V)
    (eu : U.map C.φ * D = A * U) (ev : V.map C.φ * D = A * V)
    (he : U.map C.eps = V.map C.eps) : U = V := by
  apply C.sm_ext hu hv
  intro i
  induction i with
  | zero => rw [pow_zero]; exact he
  | succ i hi =>
    have e (Z : Matrix m n S) (hz : Matrix.map Z C.φ * D = A * Z) :
        Z.map C.φ = A * Z * D⁻¹ := by rw [← hz, Matrix.mul_assoc, mul_inv h, Matrix.mul_one]
    rw [pow_succ, ← map_map, ← map_map, e _ eu, e _ ev]
    simp only [Matrix.map_mul, hi]

variable [CharZero k]
  {D : WD k (LocalWeil K)} {c : Basis m k D}

section
variable (S c)

def matAlg : End k D →ₐ[k] Matrix m m S :=
  AlgHom.ofLinearMap (mat S c c) (mat_id c) (fun _ _ => mat_comp c _ _)

theorem map_matAlg (ψ : S ≃ₐ[k] S) (F : End k D) :
    (matAlg S c F).map ψ = matAlg S c F :=
  map_mat ψ.toAlgHom _

end

/-- Semistable basis lifting Frobenius F and specializing to the WD representation. -/
structure Stripped (hb : C.IsBasis b Y) (c : Basis m k D) (F : End k D) : Prop
    extends hb.Specializes c where
  unit : IsUnit F
  rel : F * D.N = ((resChar K).val : k) • (D.N * F)
  phi : Y.map C.φ * matAlg S c F = Y

namespace Stripped

variable {h : C.IsBasis b Y} {F : End k D} (g : Stripped h c F)
include g

theorem T_eq (w) (hw : Commute F (D.r.ρ w)) : h.T w = matAlg S c (D.r.ρ w) :=
  sm_unique (g.unit.map (matAlg S c)) (h.sm_T _) (C.sm_const _)
    (h.phi_T (C.sm_const _) g.phi w)
    (by rw [map_matAlg]; exact (hw.map _).eq.symm)
    ((g.eps_T w).trans (map_mat _ _).symm)

theorem N_eq : h.N = matAlg S c D.N := by
  have hp : ((resChar K).val : k) ≠ 0 := Nat.cast_ne_zero.mpr (resChar K).prop.ne_zero
  refine sm_unique (A := ((resChar K).val : k)⁻¹ • matAlg S c F)
    (g.unit.map (matAlg S c)) h.sm_N (C.sm_const _) ?_ ?_
    (g.eps_N.trans (map_mat _ _).symm)
  · rw [Matrix.smul_mul, ← h.phi_N (A := matAlg S c F) (C.sm_const _) g.phi, inv_smul_smul₀ hp]
  · rw [map_matAlg, Matrix.smul_mul, ← map_mul, ← map_mul, g.rel,
      map_smul, inv_smul_smul₀ hp]

theorem phi_pow (i : ℕ) : Y.map ⇑(C.φ ^ i) * matAlg S c (F ^ i) = Y := by
  induction i with
  | zero => rw [pow_zero, pow_zero, map_one, mul_one]; rfl
  | succ i ih =>
    rw [pow_succ, ← map_map, pow_succ', map_mul, ← mul_assoc, ← map_matAlg S c (C.φ ^ i) F,
      ← Matrix.map_mul, g.phi, ih]

theorem act_eq_self (σ : LocalWeil K) {a : ℕ} (hd : weight σ = a)
    (he : F ^ a = D.r.ρ σ) : C.act b (toGalois K σ) Y = Y := by
  have hc : Commute F (D.r.ρ σ) := he ▸ (Commute.refl _).pow_right a
  rw [act_eq, hd, zpow_natCast, ← h.mul_T, g.T_eq σ hc,
    ← he, Matrix.map_mul, map_matAlg, g.phi_pow]

end Stripped

theorem IsBasis.Specializes.strip {h : C.IsBasis b Y}
    (hs : h.Specializes c)
    (σ : LocalWeil K) {a : ℕ} (ha : 0 < a) (hd : weight σ = a)
    (F : End k D) (he : F ^ a = D.r.ρ σ)
    (hr : F * D.N = ((resChar K).val : k) • (D.N * F)) :
    ∃ B, ∃ hb : C.IsBasis b B, Stripped hb c F := by
  have hu : IsUnit F :=
    (isUnit_pow_iff ha.ne').mp (he.symm ▸ (Group.isUnit σ).map D.r.ρ)
  have hc : MapClusterPt 1 atTop (fun i : ℕ => toGalois K σ ^ i) :=
    mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.mpr (one_mem _)
  obtain ⟨i, hfix, hi⟩ := ((hc.frequently h.period).and_eventually (eventually_gt_atTop 0)).exists
  rw [← map_pow] at hfix
  have hw : weight (σ ^ i) = (a * i : ℕ) := by
    rw [Nat.cast_mul, ← hd, weight, weight, deg_pow, mul_assoc, mul_comm]
  have e : (h.T (σ ^ i)).map C.eps = (matAlg S c F ^ (a*i)).map C.eps := by
    rw [hs.eps_T, map_pow, ← map_pow (matAlg S c), pow_mul, he]
    exact (map_mat C.eps _).symm
  obtain ⟨B, hb, he', hφ⟩ :=
    h.strip (mul_pos ha hi) (σ ^ i) hw hfix (hu.map (matAlg S c)) (C.sm_const _)
      (map_matAlg ..) e
  exact ⟨B, hb, hs.change h hb he', hu, hr, hφ⟩

/-- A central root gives a comparison frame with *all* weil equations. -/
def Stripped.frame {h : C.IsBasis b Y} {F : End k D} (g : Stripped h c F)
    (hc : ∀ w, Commute F (D.r.ρ w)) : C.comparison.Frame X D where
  m := m
  n := m
  b := b
  c := c
  Y := Y
  inv := ⟨_, mul_inv h.unit, inv_mul h.unit⟩
  smooth := h.period
  weil w := (h.mul_T w).symm.trans (congrArg (Y * ·) (g.T_eq w (hc w)))
  mono := h.mul_N.symm.trans (congrArg (Y * ·) g.N_eq)

end OAI.NumberTheory.Langlands.LocalWD.PhiRing
