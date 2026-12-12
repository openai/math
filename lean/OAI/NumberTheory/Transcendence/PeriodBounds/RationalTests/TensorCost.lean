module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.IndividualCosts

/-!
## Paying for matrices and for tensors

* The kernel price is the exponential of uniform cost on a cold price.
  Retains a cost bound when adding a spectator. Thus the kernel rule
  on any prices implements exactly the uniform-operation inheritance.
* Costs when using a fixed tensor followed by local maps.
* API for tensor norms and slips.

Solution module (keep out of TR).

Parts adapt `Schanuel.ThermalPrice.Profile` and `Schanuel.ThermalPrice.Basic` and
`PadicSchanuel.LocalWeights.MatrixLaws`, extending to
the `ConicProfile` context and general price functions, and
`PeriodBounds.FieldComparison.ExpectedCost`.
See also credits of these files.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}
variable {A : I → Type} {B : ConicProfile K}

section Cast

variable {D : Type} [Field D] (σ : K →+* D)

lemma comp_nonzero {x : X → K} (hx : x ≠ 0) : σ ∘ x ≠ 0 :=
  fun e => hx (funext fun _ => σ.injective ((congrFun e _).trans (map_zero σ).symm))

lemma comp_tmul (x : X → K) (y : Y → K) :
    σ ∘ tmul x y = tmul (σ ∘ x) (σ ∘ y) :=
  funext fun _ => map_mul ..

lemma comp_tpi [Fintype I] (x : ∀ i, A i → K) :
    σ ∘ tpi x = tpi (fun i => σ ∘ x i) :=
  funext fun _ => map_prod ..

lemma comp_sum (s : Finset I) (x : I → X → K) :
    σ ∘ ∑ i ∈ s, x i = ∑ i ∈ s, σ ∘ x i := by ext; simp

lemma map_kron_one [DecidableEq Z] (M : Matrix X Y K) :
    (M ⊗ₖ (1 : Matrix Z Z K)).map σ = M.map σ ⊗ₖ (1 : Matrix Z Z D) := by
  ext
  simp [Matrix.one_apply, apply_ite σ]

end Cast

section Cold

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {L : Layout Plane X} {N : Layout Plane Y} (B)

lemma cold_lower (L : Layout Plane X) {x} (hx : x ≠ 0) :
    1 ≤ B.ρ L x :=
  B.z.one_le _ (comp_nonzero B.incl hx)

lemma cold_le_one {x} (h : L.Pure x) : B.ρ L x ≤ 1 :=
  B.z.le_one (h.hom _)

lemma cold_res {x y} (h : N.Res y L x) : B.ρ L x ≤ B.ρ N y :=
  B.z.mono (h.hom _)

lemma cold_equiv (e : X ≃ Y) (h : L.Local N e) (y) :
    B.ρ L (y ∘ e) = B.ρ N y :=
  B.z.equiv e h fun _ => rfl

lemma cold_mul (L : Layout Plane X) (N : Layout Plane Y) (x y) :
    B.ρ (L.prod N) (tmul x y) = B.ρ L x * B.ρ N y := by
  rw [ConicProfile.ρ, comp_tmul, B.z.mul]; rfl

lemma cold_prod [Fintype I] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) (x) :
    B.ρ (Layout.pi L) (tpi x) = ∏ i, B.ρ (L i) (x i) := by
  rw [ConicProfile.ρ, comp_tpi, B.z.prod]; rfl

lemma cold_spectator [Finite Z] [Nonempty Z] [DecidableEq Z]
    (L : Layout Plane X) (N : Layout Plane Y) (R : Layout Plane Z) (M : Matrix X Y K) :
    B.ρ ((L.prod R).prod (N.prod R)) (vec (M ⊗ₖ (1 : Matrix Z Z K))) ≤
      B.ρ (L.prod N) (vec M) :=
  cold_res B (add_spectator ..)

end Cold

section Uniform

lemma pure_eye [Finite X] [DecidableEq X] (L : Layout Plane X) :
    (L.prod L).Pure (vec (1 : Matrix X X K)) :=
  (Layout.pure_eq (K := K) (L.local_fst L) (L.local_snd L)).congr
    fun _ => Matrix.one_apply.symm

variable [Fintype Y] (B) (L : Layout Plane X) (N : Layout Plane Y)

variable [Nonempty Y] [Finite X] [Nonempty X]

lemma cold_action (M : Matrix X Y K) (y) :
    B.ρ L (M *ᵥ y) ≤ B.ρ (L.prod N) (vec M) * B.ρ N y := by
  rw [← cold_mul]
  have hp : (L.prod N).Local ((L.prod N).prod N) (fun p => (p,p.2)) :=
    fun _ _ _ h => ⟨h,h.2⟩
  exact cold_res B ((Layout.res_pull _ hp).trans (Layout.res_contract L N _))

theorem burn_iff (s : Set Plane) (hN : N.supp ⊆ s)
    (M : Matrix X Y K) (b : ℝ) :
    ChargeScale B L N s M b ↔ B.ρ (L.prod N) (vec M) ≤ b := by
  refine ⟨fun h => ?_, fun h =>
    ⟨fun y => (cold_action B L N M y).trans
        (mul_le_mul_of_nonneg_right h (B.nn ..)),
      fun R _ y => (cold_action B _ _ _ y).trans
        (mul_le_mul_of_nonneg_right ((cold_spectator ..).trans h) (B.nn ..))⟩⟩
  let e := vec (1 : Matrix Y Y K)
  have ne : e ≠ 0 := by
    let i : Y := Classical.arbitrary Y
    intro he
    simpa [e, vec] using congrFun he (i,i)
  have he : B.ρ (N.prod N) e = 1 :=
    le_antisymm (cold_le_one B (pure_eye N)) (cold_lower B _ ne)
  have em : (M ⊗ₖ (1 : Matrix Y Y K)) *ᵥ e = vec M := by
    change (_ ⊗ₖ _) *ᵥ Matrix.vec ((1 : Matrix Y Y K)ᵀ) = Matrix.vec Mᵀ
    simp [Matrix.kronecker_mulVec_vec]
  simpa only [em, he, mul_one] using h.2 N hN e

end Uniform

section Perform

variable {L : Layout Plane X} {N : Layout Plane Y} {R : Layout Plane Z}

-- As Layout.Res.trans
lemma pure_comp [Fintype Y] {M : Matrix X Y K} {P : Matrix Y Z K}
    (h : (L.prod N).Pure (vec M)) (k : (N.prod R).Pure (vec P)) :
    (L.prod R).Pure (vec (M * P)) := by
  have l : ((L.prod R).prod N).Local (L.prod N) (fun p => (p.1.1,p.2)) :=
    fun _ _ _ e => ⟨e.1.1,e.2⟩
  have r : ((L.prod R).prod N).Local (N.prod R) (fun p => (p.2,p.1.2)) :=
    fun _ _ _ e => ⟨e.2,e.1.2⟩
  exact ((h.pull l).mul (k.pull r)).contract

variable [Fintype Z] [Nonempty Z] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- Perform a given operation by adjoining a fixed tensor then applying local maps.
Matrix equality just expresses that it's the same operation. -/
theorem by_adjoin (B : ConicProfile K) (M : Matrix X Y K) (r : Z → K) (E : Matrix X (Z × Y) K)
    (k : (L.prod (R.prod N)).Pure (vec E))
    (eq : ∀ i j, M i j = ∑ z, r z * E i (z,j)) :
    B.ρ (L.prod N) (vec M) ≤ B.ρ R r := by
  have l : (R.prod (L.prod N)).Local (L.prod (R.prod N))
      (fun p => (p.2.1,(p.1,p.2.2))) :=
    fun _ _ _ e => ⟨e.2.1,e.1,e.2.2⟩
  exact cold_res B ((Layout.res_iff ..).mpr ⟨_, k.pull l, fun _ => eq _ _⟩)

end Perform

section Basalt

variable [NumberField K] (v : Place K) [Fintype X] [Fintype Y]
variable (a : NumberField.InfinitePlace K) (c : FinPlace K)

lemma F_inf (x : X → K) : F (.inf a) x = eu (a.embedding ∘ x) := by
  rw [← Real.sqrt_sq (eu_nonneg _), eu_sq]
  simp [F, a.norm_embedding_eq]
  rfl

lemma F_fin (x : X → K) : F (.fin c) x = letI := nv c; OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm x := by
  let := c.abv.toNormedField
  rw [F, ite_eq_right (by simp)]
  exact PiLp.norm_toLp x

lemma F_nn (x : X → K) : 0 ≤ F v x := by
  match v with
  | .inf a => rw [F_inf]; exact eu_nonneg _
  | .fin c => let := nv c; rw [F_fin]; exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg _

lemma F_zero : F v (0 : X → K) = 0 := by
  cases v <;> simp [F_inf, F_fin]

lemma F_pos {x : X → K} (hx : x ≠ 0) : 0 < F v x := by
  match v with
  | .inf a => rw [F_inf]; exact eu_pos (comp_nonzero _ hx)
  | .fin c => let := nv c; rw [F_fin]; exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_pos hx

lemma F_mul (x : X → K) (y : Y → K) : F v (tmul x y) = F v x * F v y := by
  cases v <;> simp [F_inf, comp_tmul, eu_tmul, F_fin, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_tmul]

lemma F_prod [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (x : ∀ i, A i → K) :
    F v (tpi x) = ∏ i, F v (x i) := by
  cases v <;> simp [F_inf, comp_tpi, eu_tpi, F_fin, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_tpi]

lemma F_pow (x : X → K) (n : ℕ) : F v (tpow x n) = F v x ^ n := by
  simp [tpow, F_prod]

lemma F_equiv (e : Y ≃ X) (x : X → K) :
    F v (x ∘ e) = F v x := by
  cases v <;> simp [F_inf, ← Function.comp_assoc, eu_comp_equiv, F_fin, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_comp_equiv]

lemma F_sum (s : Finset I) (x : I → X → K) :
    F v (∑ i ∈ s, x i) ≤ ∑ i ∈ s, F v (x i) := by
  match v with
  | .inf a => simp only [F_inf, comp_sum]; exact eu_sum ..
  | .fin c => let := nv c; simp only [F_fin]; exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_sum_le ..

lemma op_inf (M : Matrix X Y K) :
    op (.inf a) M = VolumeComparison.opNorm none (M.map a.embedding) := rfl

lemma op_fin (M : Matrix X Y K) :
    op (.fin c) M = letI := nv c; OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm M := F_fin c (vec M)

lemma op_nn (M : Matrix X Y K) : 0 ≤ op v M := by
  match v with
  | .inf a => rw [op_inf]; exact VolumeComparison.opNorm_nonneg ..
  | .fin _ => exact F_nn _ (vec M)

lemma op_one [DecidableEq X] : op v (1 : Matrix X X K) ≤ 1 := by
  cases v <;> simp [op_inf, VolumeComparison.opNorm_one_le, op_fin, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_one_le]

lemma op_spectator [Fintype Z] [DecidableEq Z] (M : Matrix X Y K) :
    op v (M ⊗ₖ (1 : Matrix Z Z K)) ≤ op v M := by
  refine le_trans ?_ (mul_le_of_le_one_right (op_nn ..) (op_one (X := Z) v))
  cases v <;> simp [op_inf, map_kron_one, op_fin, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_kronecker]
  exact (VolumeComparison.opNorm_kron ..).le

lemma op_smul (c : K) (M : Matrix X Y K) :
    op v (c • M) = v.abv c * op v M := by
  cases v with
  | inf a =>
    have e : (c • M).map a.embedding = a.embedding c • M.map a.embedding := by ext; simp
    rw [op_inf, op_inf, e, VolumeComparison.opNorm_smul, a.norm_embedding_eq]; rfl
  | fin w =>
    let := nv w
    rw [op_fin, op_fin]
    exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_smul c M

-- as Schanuel.ThermalPrice.Observation policy_map etc.
lemma op_policy [DecidableEq Y] {f : X → Y} (hf : Function.Injective f) :
    op v (policy K f) ≤ 1 ∧ op v (policy K f)ᵀ ≤ 1 := by
  cases v with
  | inf a =>
    have e : (policy K f).map a.embedding = policy ℂ f := by
      ext
      simp [policy, apply_ite a.embedding]
    rw [op_inf, op_inf, Matrix.transpose_map, e,
      VolumeComparison.opNorm_none, VolumeComparison.opNorm_none, ← op_iff, ← op_iff]
    exact ⟨Op.policy hf, (Op.policy hf).transpose⟩
  | fin c =>
    let := nv c
    rw [op_fin, op_fin]
    exact ⟨(OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.policy f).le, (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.policy f).transpose.le⟩

end Basalt

variable [NumberField K] {v : Place K} {t : ℝ} {s : Set Plane} {q : Slip K}

namespace PriceExtensionBound

variable (h : PriceExtensionBound B v t s q)
include h

section Action

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
variable {L : Layout Plane X} {N : Layout Plane Y}
variable (hL : L.supp ⊆ s) (hN : N.supp ⊆ s)
include hL hN

lemma action {M : Matrix X Y K} {b r : ℝ}
    (hb : B.ρ (L.prod N) (vec M) ≤ b) (hr : op v M ≤ r) (y) :
    q.ρ L (M *ᵥ y) ≤ b * r ^ t * q.ρ N y :=
  (h.inh L hL N hN M y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hb (Real.rpow_le_rpow (op_nn ..) hr h.tpos.le)
      (Real.rpow_nonneg (op_nn ..) _) ((B.nn ..).trans hb)) (h.nn ..))

lemma pure {M : Matrix X Y K} {r : ℝ}
    (hM : (L.prod N).Pure (vec M)) (hr : op v M ≤ r) (y) :
    q.ρ L (M *ᵥ y) ≤ r ^ t * q.ρ N y := by
  simpa using h.action hL hN (cold_le_one B hM) hr y

end Action

section

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {L : Layout Plane X} {N : Layout Plane Y}
variable (hL : L.supp ⊆ s) (hN : N.supp ⊆ s)
include hL hN

lemma pull_le {f : X → Y} (hl : L.Local N f) (hf : Function.Injective f) (y) :
    q.ρ L (y ∘ f) ≤ q.ρ N y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  simpa [policy_apply] using h.pure hL hN (policy_pure hl) (op_policy v hf).1 y

lemma pull_eq {f : X → Y} (hl : L.Local N f) (hf : Function.Injective f) (y)
    (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    q.ρ L (y ∘ f) = q.ρ N y := by
  refine le_antisymm (h.pull_le hL hN hl hf y) ?_
  cases nonempty_fintype X; cases nonempty_fintype Y
  simpa [policy_transpose_apply hf y hy] using
    h.pure hN hL (policy_transpose_pure hl) (op_policy v hf).2 (y ∘ f)

lemma equiv (e : X ≃ Y) (hl : L.Local N e) (y) :
    q.ρ L (y ∘ e) = q.ρ N y :=
  h.pull_eq hL hN hl e.injective y (fun j h => (h (e.surjective j)).elim)

omit hN

lemma smul_le (c : K) (x) :
    q.ρ L (c • x) ≤ v.abv c ^ t * q.ρ L x := by
  cases nonempty_fintype X
  have k : (L.prod L).Pure (vec (c • (1 : Matrix X X K))) :=
    ((L.prod L).pure_const c).mul (pure_eye L)
  simpa [Matrix.smul_mulVec] using
    h.pure hL hL k ((op_smul ..).trans_le
      (mul_le_of_le_one_right (v.abv.nonneg _) (op_one ..))) x

lemma zero : q.ρ L 0 = 0 :=
  le_antisymm (by simpa [Real.zero_rpow h.tpos.ne'] using h.smul_le hL 0 0) (h.nn ..)

lemma smul (c : K) (x) :
    q.ρ L (c • x) = v.abv c ^ t * q.ρ L x := by
  by_cases hc : c = 0
  · simp [hc, h.zero hL, Real.zero_rpow h.tpos.ne']
  apply le_antisymm (h.smul_le hL ..)
  have k := h.smul_le hL c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc, map_inv₀, Real.inv_rpow (v.abv.nonneg _)] at k
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (v.abv.pos hc) _)).mp k

end

lemma move [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] (R : Layout Plane Z)
    (a b : Plane)
    (ha : ((Layout.atom a X).prod R).supp ⊆ s)
    (hb : ((Layout.atom b X).prod R).supp ⊆ s) (x) :
    q.ρ ((Layout.atom a X).prod R) x ≤
      2 ^ (dist a b * bits X) * q.ρ ((Layout.atom b X).prod R) x := by
  have e : B.incl ∘ vec (1 : Matrix X X K) = wire X ℂ := by
    ext
    simp [vec, Matrix.one_apply, wire, apply_ite B.incl]
  have cold : B.ρ (Layout.wire a b X) (vec 1) = 2 ^ (dist a b * bits X) := by
    rw [ConicProfile.ρ, e, B.z.wire_eq, B.tight a b]
  have k := h.action ha hb (M := 1) (b := 2 ^ (dist a b * bits X)) (by
    rw [← Matrix.one_kronecker_one]
    exact (cold_spectator ..).trans cold.le) (op_one _) x
  simpa using k

end PriceExtensionBound

lemma supports_prod {s : Set Plane} {L : Layout Plane X} {N : Layout Plane Y}
    (hL : L.supp ⊆ s) (hN : N.supp ⊆ s) : (L.prod N).supp ⊆ s :=
  (L.supp_prod N).trans (Set.union_subset hL hN)

lemma supports_pi {s : Set Plane} {L : ∀ i, Layout Plane (A i)}
    (hL : ∀ i, (L i).supp ⊆ s) : (Layout.pi L).supp ⊆ s :=
  (Layout.supp_pi L).trans (Set.iUnion_subset hL)

namespace Principles

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable (h : Principles B v t s q) (ht : 0 < t)
variable {L : Layout Plane X} {N : Layout Plane Y} (hL : L.supp ⊆ s)
include h

lemma pow (L : Layout Plane X) (hL : L.supp ⊆ s) (x) (n : ℕ) :
    q.ρ (L.pow n) (tpow x n) = q.ρ L x ^ n := by
  unfold Layout.pow tpow
  rw [h.prod _ (fun _ => hL)]
  simp

include ht

lemma trust : PriceExtensionBound B v t s q := ⟨ht, h.nn, h.inheritOp⟩

include hL

-- As Thermal.mul, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.mul
lemma mul (hN : N.supp ⊆ s) (x y) :
    q.ρ (L.prod N) (tmul x y) = q.ρ L x * q.ρ N y := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec N L i
  let a (i : Bool) : A i → K := Bool.rec y x i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun b => (b true, b false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have he : (Layout.pi l).Local (L.prod N) e := fun _ _ _ h => ⟨h true, h false⟩
  have ta : tpi a = tmul x y ∘ e := by ext; rw [tpi_apply, Fintype.prod_bool]; rfl
  have hl (i) : (l i).supp ⊆ s := by cases i; exact hN; exact hL
  rw [← (h.trust ht).equiv (supports_pi hl) (supports_prod hL hN) e he, ← ta,
    h.prod _ hl, Fintype.prod_bool]

lemma lower (x) (i : X) : v.abv (x i) ^ t ≤ q.ρ L x := by
  have h₀ := (L.supp_pow 0).trans hL
  have k := (h.trust ht).pull_le h₀ hL ((L.pow 0).local_const L i)
    (fun _ _ _ => Subsingleton.elim ..) x
  rwa [show x ∘ (fun _ => i) = x i • tpow x 0 by ext; simp [tpow],
    (h.trust ht).smul h₀, h.pow L hL, pow_zero, mul_one] at k

lemma pos {x} (hx : x ≠ 0) :
    0 < q.ρ L x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (Real.rpow_pos_of_pos (v.abv.pos hi) _).trans_le (h.lower ht hL x i)

end Principles

theorem coldActs : ColdActs where
  cold_res := @cold_res
  cold_le_one := @cold_le_one
  burn_iff := @burn_iff
  cold_spectator := @cold_spectator
  map_kron_one := @map_kron_one
  by_adjoin := @by_adjoin
  pure_comp := @pure_comp

theorem chargeActs : ChargeActs where
  F_inf := @F_inf
  F_fin := @F_fin
  F_pos := @F_pos
  F_mul := @F_mul
  pull_eq := @PriceExtensionBound.pull_eq
  smul := @PriceExtensionBound.smul
  pure := @PriceExtensionBound.pure
  move := @PriceExtensionBound.move

theorem clauseActs : ClauseActs where
  mul := @Principles.mul
  trust := @Principles.trust
  lower := @Principles.lower
  pos := @Principles.pos

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
