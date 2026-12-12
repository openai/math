module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtBasis
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! # Evaluating alternating forms

Contraction and evaluation of `Ext` on vectors. Our convention:
`eval v ω` evaluates only the homogeneous component of degree the length
of the tuple; the first contraction uses the first vector, so the evaluation
of a wedge is a plain determinant.

`...Cov` variants take complex tangent vectors, useful for bidegrees.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Complexified tangent vectors. -/
abbrev CVec (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Cov E →ₗ[ℂ] ℂ

def cVec : E →ₗ[ℝ] CVec E where
  toFun v :=
    { toFun := fun ℓ => ℓ v
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_add' _ _ := LinearMap.ext fun ℓ => ℓ.map_add _ _
  map_smul' _ _ := LinearMap.ext fun ℓ => ℓ.map_smul _ _

omit [FiniteDimensional ℝ E] in
@[simp] theorem cVec_apply (v : E) (ℓ : Cov E) : cVec v ℓ = ℓ v := by rfl

namespace Ext

/-- Interior product by a complex tangent vector. -/
def contractCov : CVec E →ₗ[ℂ] Ext E →ₗ[ℂ] Ext E :=
  (equiv E).symm.toLinearEquiv.conj.toLinearMap.comp CliffordAlgebra.contractLeft

private theorem equiv_contractCov (z : CVec E) (x : Ext E) :
    equiv E (contractCov z x) = CliffordAlgebra.contractLeft z (equiv E x) :=
  (equiv E).apply_symm_apply _

@[simp] theorem contractCov_algebraMap (z : CVec E) (c : ℂ) :
    contractCov z (algebraMap ℂ _ c) = 0 := by
  apply (equiv E).injective
  simp [equiv_contractCov]

@[simp] theorem contractCov_one (z : CVec E) : contractCov z 1 = 0 := by
  simpa using contractCov_algebraMap z 1

theorem contractCov_ι_mul (z : CVec E) (ℓ : Cov E) (x : Ext E) :
    contractCov z (ι ℓ * x) = z ℓ • x - ι ℓ * contractCov z x := by
  apply (equiv E).injective
  simp only [equiv_contractCov, map_mul, equiv_ι, map_sub, map_smul]
  exact CliffordAlgebra.contractLeft_ι_mul ..

@[simp] theorem contractCov_ι (z : CVec E) (ℓ : Cov E) :
    contractCov z (ι ℓ) = algebraMap ℂ _ (z ℓ) := by
  simpa [Algebra.algebraMap_eq_smul_one] using contractCov_ι_mul z ℓ 1

@[simp] theorem contractCov_contractCov (z : CVec E) (x : Ext E) :
    contractCov z (contractCov z x) = 0 := by
  apply (equiv E).injective
  simp [equiv_contractCov, CliffordAlgebra.contractLeft_contractLeft]

theorem contractCov_comm (z w : CVec E) (x : Ext E) :
    contractCov z (contractCov w x) = -contractCov w (contractCov z x) := by
  apply (equiv E).injective
  simp only [equiv_contractCov, map_neg]
  exact CliffordAlgebra.contractLeft_comm ..

theorem contractCov_mul (z : CVec E) (x y : Ext E) :
    contractCov z (x * y) = contractCov z x * y + sign x * contractCov z y := by
  induction x using left_induction with
  | algebraMap => simp [← Algebra.smul_def]
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; exact add_add_add_comm ..
  | ι_mul ℓ x hx =>
    rw [mul_assoc, contractCov_ι_mul, contractCov_ι_mul, hx]
    simp [mul_add, sub_mul, mul_assoc, ← sub_eq_add_neg, sub_add_eq_sub_sub]

theorem contractCov_map (f : Cov E →ₗ[ℂ] Cov F) (z : CVec F) (x : Ext E) :
    contractCov z (map f x) = map f (contractCov (z.comp f) x) := by
  induction x using left_induction <;> simp_all [contractCov_ι_mul]

theorem contractCov_scale (z : CVec E) (c : ℂ) (x : Ext E) :
    contractCov z (scale c x) = c • scale c (contractCov z x) := by
  rw [scale_def, contractCov_map,
    show z.comp (c • LinearMap.id) = c • z by ext; simp,
    map_smul, LinearMap.smul_apply, map_smul]

theorem contractCov_sign (z : CVec E) (x : Ext E) :
    contractCov z (sign x) = -sign (contractCov z x) := by simp [sign, contractCov_scale]

variable {x : Ext E} {k : ℤ}

theorem HasDeg.contractCov (hx : HasDeg x k) (z : CVec E) :
    HasDeg (contractCov z x) (k-1) := by
  unfold HasDeg at *
  apply smul_right_injective _ (two_ne_zero (α := ℂ))
  beta_reduce
  rw [← contractCov_scale, hx, map_smul, smul_smul, ← zpow_one_add₀ (by norm_num)]
  simp

theorem proj_contractCov (k : ℤ) (z : CVec E) (x : Ext E) :
    proj k (contractCov z x) = contractCov z (proj (k+1) x) := by
  induction x using homogeneous_induction with
  | add => simp_all
  | hom m x hx =>
    simp only [(hx.contractCov z).proj_eq, hx.proj_eq, eq_sub_iff_add_eq]
    split <;> simp

/-- Interior product by a (real) tangent vector. -/
def contract : E →ₗ[ℝ] Ext E →ₗ[ℂ] Ext E :=
  (contractCov.restrictScalars ℝ).comp cVec

theorem contract_def (v : E) : contract v = contractCov (cVec v) := by rfl

@[simp] theorem contract_algebraMap (v : E) (c : ℂ) :
    contract v (algebraMap ℂ _ c) = 0 := contractCov_algebraMap ..
@[simp] theorem contract_one (v : E) : contract v 1 = 0 := contractCov_one _
@[simp] theorem contract_ι (v : E) (ℓ : Cov E) :
    contract v (ι ℓ) = algebraMap ℂ _ (ℓ v) := by simp [contract_def]

@[simp] theorem contract_contract (v : E) (x : Ext E) :
    contract v (contract v x) = 0 := contractCov_contractCov ..

theorem contract_comm (v w : E) (x : Ext E) :
    contract v (contract w x) = -contract w (contract v x) := contractCov_comm ..

theorem contract_ι_mul (v : E) (ℓ : Cov E) (x : Ext E) :
    contract v (ι ℓ * x) = ℓ v • x - ι ℓ * contract v x := by
  simp [contract_def, contractCov_ι_mul]

theorem contract_mul (v : E) (x y : Ext E) :
    contract v (x * y) = contract v x * y + sign x * contract v y := contractCov_mul ..

theorem contract_pull (g : E →L[ℝ] F) (v : E) (x : Ext F) :
    contract v (pull g x) = pull g (contract (g v) x) := by
  rw [contract_def, contract_def, pull_def, contractCov_map]
  rw [show (cVec v).comp (pre g) = cVec (g v) by ext; simp]

theorem contract_scale (v : E) (c : ℂ) (x : Ext E) :
    contract v (scale c x) = c • scale c (contract v x) := contractCov_scale ..

theorem contract_sign (v : E) (x : Ext E) :
    contract v (sign x) = -sign (contract v x) := contractCov_sign ..

theorem HasDeg.contract (hx : HasDeg x k) (v : E) :
    HasDeg (contract v x) (k-1) := hx.contractCov _

theorem proj_contract (k : ℤ) (v : E) (x : Ext E) :
    proj k (contract v x) = contract v (proj (k+1) x) := proj_contractCov ..

variable {m n : ℕ}

/-- Evaluation at a complex tuple. -/
def evalCov : {n : ℕ} → (Fin n → CVec E) → Ext E →ₗ[ℂ] ℂ
  | 0, _ => aug.toLinearMap
  | _+1, z => (evalCov (fun i => z i.succ)).comp (contractCov (z 0))

@[simp] theorem evalCov_zero (z : Fin 0 → CVec E) (x : Ext E) : evalCov z x = aug x := by
  simp [evalCov]

theorem evalCov_succ (z : Fin (n+1) → CVec E) (x : Ext E) :
    evalCov z x = evalCov (fun i => z i.succ) (contractCov (z 0) x) := by
  rw [evalCov]; rfl

@[simp] theorem evalCov_proj_self (z : Fin n → CVec E) (x : Ext E) :
    evalCov z (proj n x) = evalCov z x := by
  induction n generalizing x with
  | zero => simp [proj_zero]
  | succ n ih => rw [evalCov_succ, evalCov_succ z, Nat.cast_succ, ← proj_contractCov, ih]

theorem evalCov_proj (z : Fin n → CVec E) (k : ℤ) (x : Ext E) :
    evalCov z (proj k x) = if k = n then evalCov z x else 0 := by
  split
  · subst k; simp
  · rw [← evalCov_proj_self, proj_proj, ite_eq_right (Ne.symm ‹_›), map_zero]

theorem HasDeg.evalCov_eq_zero (hx : HasDeg x k) (z : Fin n → CVec E) (h : k ≠ n) :
    evalCov z x = 0 := by
  rw [← hx.proj_self, evalCov_proj, ite_eq_right h]

theorem evalCov_map (f : Cov E →ₗ[ℂ] Cov F) (z : Fin n → CVec F) (x : Ext E) :
    evalCov z (map f x) = evalCov (fun i => (z i).comp f) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [evalCov_succ, evalCov_succ (fun i => (z i).comp f), contractCov_map, ih]

theorem evalCov_ι_mul (z : Fin (n+1) → CVec E) (ℓ : Cov E) (x : Ext E) :
    evalCov z (ι ℓ * x) =
      ∑ i : Fin (n+1), (-1 : ℂ) ^ (i : ℕ) * z i ℓ * evalCov (fun j => z (i.succAbove j)) x := by
  induction n generalizing x with
  | zero => simp [evalCov_succ, contractCov_ι_mul]
  | succ n ih =>
    rw [evalCov_succ, contractCov_ι_mul, map_sub, map_smul, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, smul_eq_mul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [evalCov_succ (fun j => z (i.succ.succAbove j)) x]
      simp [pow_succ]

theorem evalCov_wedge (z : Fin n → CVec E) (v : Fin n → Cov E) :
    evalCov z (wedge n v) = (Matrix.of fun i j => z j (v i)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wedge_succ, evalCov_ι_mul, Matrix.det_succ_row_zero]
    simp only [ih]
    rfl

/-- Evaluate on a tuple of real vectors, detecting only that degree. -/
def eval (v : Fin n → E) : Ext E →ₗ[ℂ] ℂ := evalCov (fun i => cVec (v i))

theorem eval_def (v : Fin n → E) : eval v = evalCov (fun i => cVec (v i)) := by rfl

@[simp] theorem eval_zero (v : Fin 0 → E) (x : Ext E) : eval v x = aug x := evalCov_zero ..

theorem eval_succ (v : Fin (n+1) → E) (x : Ext E) :
    eval v x = eval (fun i => v i.succ) (contract (v 0) x) :=
  evalCov_succ (fun i => cVec (v i)) x

@[simp] theorem eval_ι (v : Fin 1 → E) (ℓ : Cov E) : eval v (ι ℓ) = ℓ (v 0) := by
  simp [eval_succ]

theorem eval_pull (g : E →L[ℝ] F) (v : Fin n → E) (x : Ext F) :
    eval v (pull g x) = eval (fun i => g (v i)) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [eval_succ, eval_succ (fun i => g (v i)), contract_pull, ih]

@[simp] theorem eval_proj_self (v : Fin n → E) (x : Ext E) :
    eval v (proj n x) = eval v x := evalCov_proj_self ..

theorem eval_proj (v : Fin n → E) (k : ℤ) (x : Ext E) :
    eval v (proj k x) = if k = n then eval v x else 0 := evalCov_proj ..

theorem HasDeg.eval_eq_zero (hx : HasDeg x k) (v : Fin n → E) (h : k ≠ n) :
    eval v x = 0 := hx.evalCov_eq_zero _ h

theorem eval_ι_mul (v : Fin (n+1) → E) (ℓ : Cov E) (x : Ext E) :
    eval v (ι ℓ * x) =
      ∑ i : Fin (n+1), (-1 : ℂ) ^ (i : ℕ) * ℓ (v i) * eval (fun j => v (i.succAbove j)) x := by
  simp only [eval_def, evalCov_ι_mul, cVec_apply]

theorem eval_wedge (v : Fin n → E) (w : Fin n → Cov E) :
    eval v (wedge n w) = (Matrix.of fun i j => w i (v j)).det := by
  simp only [eval_def, evalCov_wedge, cVec_apply]

private theorem exists_evalCov_alt (n : ℕ) (x : Ext E) :
    ∃ a : CVec E [⋀^Fin n]→ₗ[ℂ] ℂ, ∀ z, a z = evalCov z x := by
  simp_rw [← evalCov_proj_self _ x]
  generalize hy : proj n x = y
  have h : HasDeg y n := hy ▸ hasDeg_proj _ _
  clear hy x
  induction h using HasDeg.wedge_induction with
  | wedge v =>
    let L : CVec E →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun z i => z (v i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨Matrix.detRowAlternating.compLinearMap L, fun z => ?_⟩
    rw [evalCov_wedge, ← Matrix.det_transpose]; rfl
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by simp [ha,hb]⟩
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨c • a, by simp [ha]⟩

/-- `evalCov` as alternating map. -/
def toAltCov (n : ℕ) : Ext E →ₗ[ℂ] (CVec E [⋀^Fin n]→ₗ[ℂ] ℂ) where
  toFun x := (exists_evalCov_alt n x).choose
  map_add' _ _ := by
    ext; rw [(exists_evalCov_alt _ _).choose_spec]; simp [(exists_evalCov_alt _ _).choose_spec]
  map_smul' _ _ := by
    ext; rw [(exists_evalCov_alt _ _).choose_spec]; simp [(exists_evalCov_alt _ _).choose_spec]

theorem toAltCov_apply (x : Ext E) (z : Fin n → CVec E) :
    toAltCov n x z = evalCov z x := (exists_evalCov_alt _ _).choose_spec _

private def realPart :
    (CVec E [⋀^Fin n]→ₗ[ℂ] ℂ) →ₗ[ℂ] (E [⋀^Fin n]→ₗ[ℝ] ℂ) where
  toFun a :=
    let b : CVec E [⋀^Fin n]→ₗ[ℝ] ℂ :=
      ⟨a.toMultilinearMap.restrictScalars ℝ, a.map_eq_zero_of_eq'⟩
    b.compLinearMap cVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `eval` as alternating map. -/
def toAlt (n : ℕ) : Ext E →ₗ[ℂ] (E [⋀^Fin n]→ₗ[ℝ] ℂ) :=
  realPart.comp (toAltCov n)

theorem toAlt_apply (x : Ext E) (v : Fin n → E) :
    toAlt n x v = eval v x := toAltCov_apply x (fun i => cVec (v i))

variable {I : Type*} [LinearOrder I]

theorem repr_eq_evalCov (b : Basis I ℂ (Cov E)) (x : Ext E) {s : Finset I} (h : s.card = n) :
    (basis b).repr x s = evalCov (fun i => b.coord (s.orderEmbOfFin h i)) x := by
  induction x using basis_induction (basis b) with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | smul c x hx => simp [hx]
  | basis t =>
    rw [Basis.repr_self_apply]
    split
    · subst t
      rw [basis_of_card b h, evalCov_wedge]
      apply Eq.symm
      refine (congrArg Matrix.det ?_).trans Matrix.det_one
      ext i j
      simp only [Matrix.of_apply, Matrix.one_apply, Basis.coord_apply, Basis.repr_self_apply,
        (s.orderEmbOfFin h).injective.eq_iff]
    · rename_i hne
      symm
      by_cases ht : t.card = n
      · rw [basis_of_card b ht, evalCov_wedge]
        obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp (show ¬ s ⊆ t from fun hst =>
          hne (Finset.eq_of_subset_of_card_le hst (by omega)).symm)
        obtain ⟨j,rfl⟩ : i ∈ Set.range (s.orderEmbOfFin h) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        apply Matrix.det_eq_zero_of_column_eq_zero j
        intro i
        rw [Matrix.of_apply, Basis.coord_apply, Basis.repr_self_apply, ite_eq_right]
        exact fun hij => hit (hij ▸ t.orderEmbOfFin_mem ht i)
      · exact (hasDeg_basis _ _).evalCov_eq_zero _ (by omega)

theorem repr_eq_eval (b : Basis I ℝ E) (x : Ext E) {s : Finset I} (h : s.card = n) :
    (basis (Cov.dual b)).repr x s = eval (fun i => b (s.orderEmbOfFin h i)) x := by
  have e (i) : (Cov.dual b).coord i = cVec (b i) := by
    ext; simp [Cov.repr_dual]
  rw [repr_eq_evalCov _ _ h, eval_def]; simp only [e]

theorem ext_eval {x y : Ext E} (h : ∀ n (v : Fin n → E), eval v x = eval v y) : x = y := by
  refine (basis (Cov.dual (finBasis ℝ E))).ext_elem fun s => ?_
  rw [repr_eq_eval _ _ rfl, repr_eq_eval _ _ rfl]
  exact h _ _

theorem HasDeg.ext_eval {x y : Ext E} (hx : HasDeg x n) (hy : HasDeg y n)
    (h : ∀ v : Fin n → E, eval v x = eval v y) : x = y := by
  refine Ext.ext_eval fun m v => ?_
  by_cases e : n = m
  · subst m; exact h _
  · rw [hx.eval_eq_zero _ (by omega), hy.eval_eq_zero _ (by omega)]

theorem toAlt_surjective (n : ℕ) : Function.Surjective (toAlt (E := E) n) := by
  let b := finBasis ℝ E
  intro a
  let f (s : Finset _) := if h : s.card = n then a (fun i => b (s.orderEmbOfFin h i)) else 0
  obtain ⟨x,hx⟩ := (basis (Cov.dual b)).equivFun.surjective f
  have h (s : Finset _) (hs : s.card = n) :
      toAlt n x (fun i => b (s.orderEmbOfFin hs i)) = a (fun i => b (s.orderEmbOfFin hs i)) := by
    rw [toAlt_apply, ← repr_eq_eval]
    simpa [f,hs] using congrFun hx s
  refine ⟨x,b.ext_alternating fun v hv => ?_⟩
  let σ := Tuple.sort v
  let s := Finset.univ.image v
  have hs : s.card = n := by
    unfold s; rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have e : v ∘ σ = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (by simp [s])
      ((Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective))
  apply MulAction.injective σ.sign
  dsimp only
  rw [← AlternatingMap.map_perm, ← AlternatingMap.map_perm,
    show (fun i => b (v i)) ∘ σ = b ∘ (v ∘ σ) from rfl, e]
  exact h _ _

theorem toAlt_proj (n : ℕ) (x : Ext E) : toAlt n (proj n x) = toAlt n x := by
  ext; simp [toAlt_apply]

/-- The degree n piece really is the space of alternating maps of that arity. -/
def toAltEquiv (n : ℕ) : piece (E := E) (n:ℤ) ≃ₗ[ℂ] (E [⋀^Fin n]→ₗ[ℝ] ℂ) :=
  LinearEquiv.ofBijective ((toAlt n).comp (piece _).subtype) (by
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
      change toAlt n x = toAlt n y at h
      exact Subtype.ext (HasDeg.ext_eval hx hy (by simp [← toAlt_apply,h]))
    · intro a
      obtain ⟨x,rfl⟩ := toAlt_surjective n a
      exact ⟨⟨proj n x,hasDeg_proj _ _⟩,toAlt_proj _ _⟩)

@[simp] theorem toAltEquiv_apply (n : ℕ) (x : piece (E := E) (n:ℤ)) :
    toAltEquiv n x = toAlt n x := by rfl

end Ext
end OAI.NumberTheory.Transcendence.Analytic
