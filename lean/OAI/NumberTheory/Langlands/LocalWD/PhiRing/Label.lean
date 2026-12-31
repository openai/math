module

public import OAI.NumberTheory.Langlands.LocalWD.PhiRing.Strip
import OAI.NumberTheory.Langlands.LocalWeil.Dense

/-!
# Labels on periods

Evaluating smooth period columns on a constants component.
Application to crystalline periods.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.PhiRing

open Filter Topology LocalWeil WeilDegree Module

set_option autoImplicit false

variable {k K S L : Type} [Field k]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [CommRing S] [Algebra k S] [Field L] [Algebra k L]

variable {m : Type} [Fintype m] [DecidableEq m]
  {X : FRep k (AbsGal K)}
  (C : PhiRing k K S L) (b : Basis m k X)


section Col

variable {V : Type} [AddCommGroup V] [Module k V]
variable (S) (c : Basis m k V)

section
omit [DecidableEq m]

/-- Column matrix in given basis. -/
def col : V →ₗ[k] Matrix m Unit S where
  toFun x := Matrix.of fun i _ => algebraMap k S (c.repr x i)
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp [Algebra.smul_def]

omit [Fintype m] in
theorem map_col (x) (f : S →ₐ[k] L) :
    (col S c x).map f = col L c x :=
  Matrix.ext fun _ _ => f.commutes _

omit [Fintype m] in
theorem col_injective : Function.Injective (col L c) := by
  intro x y h
  apply c.repr.injective
  exact Finsupp.ext fun i => (algebraMap k L).injective (Matrix.ext_iff.mpr h i ())

theorem mem_col (M : Matrix m Unit S)
    (h : ∀ i j, ∃ a, algebraMap k S a = M i j) : ∃ x, col S c x = M := by
  choose a e using fun i => h i ()
  obtain ⟨x, hx⟩ := c.equivFun.surjective a
  exact ⟨x, Matrix.ext fun i _ => (congrArg _ (congrFun hx i)).trans (e i)⟩

end

theorem col_map (f : End k V) (x : V) :
    col S c (f x) = mat S c c f * col S c x := by
  ext i j
  change algebraMap k S (c.repr (f x) i) = ∑ j', _
  rw [← LinearMap.toMatrix_mulVec_repr c]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rfl

end Col

variable [CharZero k] {C b} {Y : Matrix m m S}
  {D : WD k (LocalWeil K)} {c : Basis m k D}

namespace IsBasis

def Labels (_h : C.IsBasis b Y) (c : Basis m k D)
    (l : Matrix m Unit S →ₗ[k] D) : Prop :=
  ∀ U, C.IsPeriod b U → col L c (l U) = (Y⁻¹ * U).map C.eps

theorem exists_labels (h : C.IsBasis b Y) (c : Basis m k D) : ∃ l, h.Labels c l := by
  obtain ⟨g, hg⟩ := (col L c).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (col_injective c))
  let m₀ : Matrix m Unit S →ₗ[k] Matrix m Unit L := {
    toFun U := (Y⁻¹ * U).map C.eps
    map_add' _ _ := by rw [Matrix.mul_add]; exact Matrix.ext fun i j => map_add C.eps _ _
    map_smul' _ _ := by rw [Matrix.mul_smul]; exact Matrix.ext fun i j => map_smul C.eps _ _ }
  refine ⟨g.comp m₀, fun U hu => ?_⟩
  obtain ⟨x, hx⟩ := mem_col L c (m₀ U) (C.sm_rigid (h.sm_inv_mul hu)).2.2
  change col L c (g (m₀ U)) = m₀ U
  rw [← hx]
  exact congrArg _ (DFunLike.congr_fun hg x)

namespace Labels

variable {h : C.IsBasis b Y} {l : Matrix m Unit S →ₗ[k] D}
  (hl : h.Labels c l) {U V : Matrix m Unit S}
include hl

theorem eq_of_labels (hu : C.IsPeriod b U) (hv : C.IsPeriod b V)
    (e : ∀ i : ℕ, l (U.map ⇑(C.φ ^ i)) = l (V.map ⇑(C.φ ^ i))) :
    U = V := by
  apply h.period_ext hu hv
  intro i
  have hm := congrArg (col L c) (e i)
  rw [← zpow_natCast, hl _ (hu.phi_zpow _), hl _ (hv.phi_zpow _)] at hm
  have he := congrArg (Y.map C.eps * ·) hm
  rwa [← Matrix.map_mul, h.mul_inv_cancel, ← Matrix.map_mul, h.mul_inv_cancel,
    zpow_natCast] at he

variable (hs : h.Specializes c)
include hs

theorem weil_label (hu : C.IsPeriod b U) (w) :
    l (C.weil b w U) = D.r.ρ w (l U) := by
  apply col_injective (L := L) c
  rw [hl _ (hu.weil' _), col_map, hl _ hu, ← hs.eps_T, ← Matrix.map_mul]
  congr 1
  apply h.cancel
  rw [h.mul_inv_cancel, ← Matrix.mul_assoc, h.mul_T,
    ← weil_mul_right _ (h.sm_inv_mul hu), h.mul_inv_cancel]

theorem diff_label (hu : C.IsPeriod b U) :
    l (U.map C.d) = D.N (l U) := by
  apply col_injective (L := L) c
  rw [hl _ hu.diff, col_map, hl _ hu, ← hs.eps_N, ← Matrix.map_mul]
  congr 1
  apply h.cancel
  rw [h.mul_inv_cancel, ← Matrix.mul_assoc, h.mul_N]
  nth_rw 1 [← h.mul_inv_cancel (U := U)]
  rw [deriv_mul, (C.sm_rigid (h.sm_inv_mul hu)).1, Matrix.mul_zero, add_zero]

end Labels
end IsBasis

omit [CharZero k] in
theorem IsPeriod.invariant_iff {n : Type} {Z : Matrix m n S} (hu : C.IsPeriod b Z) :
    (∀ g, C.act b g Z = Z) ↔ ∀ w, C.act b (toGalois K w) Z = Z := by
  refine ⟨fun h w => h _, fun h g => ?_⟩
  have tg : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have hc : Continuous (fun x => g⁻¹ * x) := by fun_prop
    simpa using hc.tendsto g
  obtain ⟨x, hx, w, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_toGalois K g) _
    (tg.eventually hu)
  change C.act b (g⁻¹ * toGalois K w) Z = Z at hx
  nth_rw 1 [← hx]
  rw [← act_mul, mul_inv_cancel_left, h]

omit [Fintype m] [DecidableEq m] [CharZero k] in
theorem fixed_phi_zpow {n : Type} {U : Matrix m n S} (hf : U.map C.φ = U) (i : ℤ) :
    U.map ⇑(C.φ ^ i) = U := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i h => rw [zpow_add, zpow_one, ← map_map, hf, h]
  | pred i h =>
    nth_rw 1 [← hf]
    rw [map_map, zpow_sub, zpow_one, mul_assoc, inv_mul_cancel, mul_one, h]

namespace IsBasis.Labels

variable {h : C.IsBasis b Y} {l : Matrix m Unit S →ₗ[k] D}
  (hl : h.Labels c l) (hs : h.Specializes c)
  {U : Matrix m Unit S} (hu : C.IsPeriod b U) (hf : U.map C.φ = U)
include hl hs hu hf

theorem fixed_galois_iff :
    (∀ g, C.act b g U = U) ↔ ∀ w, D.r.ρ w (l U) = l U := by
  rw [hu.invariant_iff]
  apply forall_congr'
  intro w
  have hf' : (C.weil b w U).map C.φ = C.weil b w U := by rw [← weil_phi, hf]
  rw [act_eq, fixed_phi_zpow hf', ← hl.weil_label hs hu]
  refine ⟨fun he => congrArg _ he, fun he => hl.eq_of_labels (hu.weil' w) hu fun i => ?_⟩
  rw [← zpow_natCast, fixed_phi_zpow hf', fixed_phi_zpow hf, he]

theorem fixed_diff_iff : U.map C.d = 0 ↔ D.N (l U) = 0 := by
  rw [← hl.diff_label hs hu]
  refine ⟨fun he => by rw [he, map_zero], fun he => ?_⟩
  have hz : C.IsPeriod b (0 : Matrix m Unit S) :=
    .of_forall fun g => by simp [act]
  apply hl.eq_of_labels hu.diff hz
  intro i
  rw [Matrix.map_zero, map_zero, ← zpow_natCast]
  have e : (U.map ⇑(C.φ ^ (i : ℤ))).map C.d =
      ((resChar K).val : k) ^ (i : ℤ) • (U.map C.d).map ⇑(C.φ ^ (i : ℤ)) :=
    Matrix.ext fun _ _ => C.d_phi_zpow _ _
  rw [fixed_phi_zpow hf] at e
  rw [e, map_smul, smul_eq_zero] at he
  exact he.resolve_left (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (resChar K).prop.ne_zero))
  exact map_zero _

end IsBasis.Labels

theorem IsBasis.Labels.exists_fixed
    {h : C.IsBasis b Y} {l : Matrix m Unit S →ₗ[k] D}
    (hl : h.Labels c l)
    {F : End k D} (hs : Stripped h c F)
    {v : D} {a : ℕ} (ha : 0 < a) (hv : (F ^ a) v = v) :
    ∃ U, C.IsPeriod b U ∧ U.map C.φ = U ∧ l U = v := by
  let z (i : ℕ) := col S c ((F ^ i) v)
  have hz (i) : C.Sm (z i) :=
    Filter.Eventually.of_forall fun g => Matrix.ext fun _ _ => (C.t g).commutes _
  obtain ⟨V, hsV, e⟩ := C.sm_lift z hz ha fun i => by
    simp only [z, pow_add, Module.End.mul_apply, hv]
  have hY := h.period.mul hsV
  have hφ : V.map C.φ = matAlg S c F * V := by
    have : C.Sm (matAlg S c F) := C.sm_const _
    apply C.sm_ext (C.sm_phi hsV) (C.sm_mul this hsV)
    intro i
    rw [map_map, ← pow_succ, e, Matrix.map_mul (f := C.φ ^ i), map_matAlg, Matrix.map_mul,
      e, ← Matrix.map_mul]
    unfold z
    rw [pow_succ', Module.End.mul_apply, col_map]
    rfl
  refine ⟨Y * V, hY, ?_, col_injective (L := L) c ?_⟩
  · rw [Matrix.map_mul, hφ, ← Matrix.mul_assoc, hs.phi]
  · rw [hl _ hY, ← Matrix.mul_assoc, inv_mul h.unit, Matrix.one_mul]
    specialize e 0
    rw [pow_zero, show z 0 = col S c v by simp [z], map_col] at e
    exact e

end OAI.NumberTheory.Langlands.LocalWD.PhiRing
