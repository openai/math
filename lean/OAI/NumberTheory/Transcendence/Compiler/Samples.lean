module

public import OAI.NumberTheory.Transcendence.Compiler.Basic
public import OAI.NumberTheory.Transcendence.Shared.Grid.Mv
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Grid
variable {B ι K : Type*} [Fintype B] [Fintype ι] [NormedField K]
  {z : B → ι → K} {x : B → K} {h t : ℝ}

theorem norm_eval_mvL (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t) (hx : ∀ b, ‖x b‖ ≤ exp t)
    (i : B → ι) :
    ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+2) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  rw [eval_mvL, norm_prod, Real.exp_nat_mul, ← Finset.card_univ (α := B),
    ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro b _
  let D := exp (((card ι - 1 : ℕ) : ℝ) * t) * exp (card ι * (2*h+1))
  refine (norm_sum_le _ _).trans ?_
  have hj (j : Fin (card ι)) : ‖x b‖ ^ j.val ≤ exp (((card ι - 1 : ℕ) : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx b) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp ht) (Nat.le_pred_of_lt j.isLt))
  refine (Finset.sum_le_card_nsmul _ _ D (fun j _ => ?term)).trans ?_
  case term =>
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hj j) ((hz b).small_lagrange j _) (norm_nonneg _) (Real.exp_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D by unfold D; positivity)).trans ?_
  unfold D
  rw [← Real.exp_add, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

theorem sum_norm_eval_mvL [DecidableEq B] (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    ∑ i : B → ι, ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+3) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => norm_eval_mvL hz ht hx i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

end Grid

namespace Compiler.Samples

/-! ## Resolution calculus -/

variable {A B S T : Type}

/-- Recover evaluation at a single point x. -/
def Recovers [Fintype S] (d : ℕ) (h : ℝ) (W : S → B → ℂ) (x : B → ℂ) : Prop :=
  ∃ a : S → ℂ,
    (∑ i, ‖a i‖) ≤ exp h ∧
    ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
      eval x p = ∑ i, a i * eval (W i) p

section

variable {W : S → B → ℂ} {x : B → ℂ} {d : ℕ} {h h' : ℝ} [Fintype S] [Fintype T]

theorem Recovers.mono {d' : ℕ} (r : Recovers d h W x) (hd : d' ≤ d) (hh : h ≤ h') :
    Recovers d' h' W x := by
  obtain ⟨a, ha, he⟩ := r
  exact ⟨a, ha.trans (Real.exp_le_exp.mpr hh), fun p hp => he p (hp.trans hd)⟩

theorem Recovers.trans {V : T → B → ℂ}
    (r : Recovers d h W x) (s : ∀ i, Recovers d h' V (W i)) :
    Recovers d (h+h') V x := by
  obtain ⟨a, ha, he⟩ := r
  choose b hb hf using s
  refine ⟨fun j => ∑ i, a i * b i j, ?_, ?_⟩
  · rw [Real.exp_add]
    refine (Finset.sum_le_sum (fun j _ => norm_sum_le _ _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg h'))
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
  · intro p hp
    rw [he p hp]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hf i p hp]
    simp only [Finset.mul_sum, mul_assoc]

theorem Recovers.point (i : S) : Recovers d 0 W (W i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · simp [apply_ite norm]
  · simp

variable [Fintype B]

theorem Resolves.recovers (r : Resolves d h W) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    Recovers d (h + card B * (d : ℝ) * t) W x :=
  r _ ht x hx

theorem Resolves.mono (r : Resolves d h W) (hh : h ≤ h') : Resolves d h' W :=
  fun _ ht _ hx => (r.recovers ht hx).mono le_rfl (by gcongr)

theorem Resolves.of_comp (f : T → S) (r : Resolves d h (W ∘ f)) : Resolves d h W := by
  intro t ht x hx
  exact ((r.recovers ht hx).trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)

omit [Fintype B] in
theorem Recovers.map (r : Recovers d h W x)
    (f : (B → ℂ) → (A → ℂ)) (g : A → MvPolynomial B ℂ)
    (hd : ∀ i, (g i).totalDegree ≤ 1)
    (hf : ∀ z i, eval z (g i) = f z i) :
    Recovers d h (f ∘ W) (f x) := by
  obtain ⟨a, ha, he⟩ := r
  refine ⟨a, ha, fun p hp => ?_⟩
  have e (z) : eval z (bind₁ g p) = eval (f z) p := by
    calc
      _ = eval (fun i => eval z (g i)) p := eval₂Hom_bind₁ ..
      _ = _ := by rw [show (fun i => eval z (g i)) = f z from funext (hf z)]
  rw [← e, he _ ((totalDegree_bind₁_le hd p).trans (by simpa using hp))]
  simp only [e, Function.comp_apply]

theorem Resolves.reindex [Fintype A] (r : Resolves d h W) (e : B ≃ A) :
    Resolves d h (fun i => W i ∘ e.symm) := by
  intro t ht z hz
  have s := (r.recovers (x := z ∘ e) ht (fun b => hz _)).map
    (fun q => q ∘ e.symm) (fun i => X (e.symm i))
    (by simp) (by simp)
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    Fintype.card_congr e] at s
  exact s

theorem Recovers.affine (r : Recovers d h W x) (M : Matrix A B ℂ) (c : A → ℂ) :
    Recovers d h (fun i => M *ᵥ W i + c) (M *ᵥ x + c) :=
  Recovers.map r (fun z => M *ᵥ z + c) (PolyAction.affine M c)
    (PolyAction.totalDegree_affine_le M c) (PolyAction.eval_affine M c)

omit [Fintype B] in
theorem Recovers.of_comp (f : T → S) (r : Recovers d h (W ∘ f) x) : Recovers d h W x :=
  (r.trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)

/-- Triangular joining. Samples in the second set of coordinates
may depend arbitrarily on the first index. -/
theorem Resolves.prod [Fintype A] {V : S → T → A → ℂ}
    (r : Resolves d h W) (s : ∀ i, Resolves d h' (V i)) :
    Resolves d (h+h') (fun i : S × T => Sum.elim (W i.1) (V i.1 i.2)) := by
  intro t ht z hz
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz' : Sum.elim x y = z := funext (by rintro (_|_) <;> rfl)
  have r' := (r.recovers (x := x) ht (fun b => hz _)).map (fun p => Sum.elim p y)
    (Sum.elim X (fun a => C (y a))) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)
  rw [hz'] at r'
  rw [Fintype.card_sum, Nat.cast_add]
  rw [show h+h' + ((card B : ℝ) + card A) * d * t =
    (h + card B * (d : ℝ) * t) + (h' + card A * (d : ℝ) * t) by ring]
  refine r'.trans (fun i => Recovers.of_comp (Prod.mk i) ?_)
  exact ((s i).recovers (x := y) ht (fun a => hz _)).map (Sum.elim (W i))
    (Sum.elim (fun b => C (W i b)) X) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)

theorem Resolves.inv_of_affine [DecidableEq B] {M : Matrix B B ℂ} {c : B → ℂ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hd : 1 ≤ d) :
    ∃ N : Matrix B B ℂ, N * M = 1 := by
  have lift (x : B → ℂ) : ∃ y, M *ᵥ y = x := by
    have hx (b) : ‖(x+c) b‖ ≤ exp ‖x+c‖ :=
      (norm_le_pi_norm (x+c) b).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    obtain ⟨a, -, he⟩ := r _ (norm_nonneg _) _ hx
    refine ⟨∑ i, a i • W i, ?_⟩
    rw [Matrix.mulVec_sum]
    ext b
    have hp : (X b - C (c b)).totalDegree ≤ d :=
      (totalDegree_sub ..).trans (by simpa using hd)
    simpa [Matrix.mulVec_smul] using (he _ hp).symm
  let Id : Matrix B B ℂ := 1
  choose y hy using (fun b => lift (fun i => Id i b))
  refine ⟨Matrix.of (fun i b => y b i), mul_eq_one_comm.mpr ?_⟩
  ext i b
  exact congrFun (hy b) i

/-- Change coordinates to a resolving set. No inverse norm needed, or
even a separate invertibility proof. -/
theorem Resolves.of_affine (M : Matrix B B ℂ) (c : B → ℂ) {u : ℝ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hu : 0 ≤ u)
    (hM : ∀ i j, ‖M i j‖ ≤ exp u) (hc : ∀ i, ‖c i‖ ≤ exp u) :
    Resolves d (h + card B * (d : ℝ) * (u + card B)) W := by
  classical
  intro t ht z hz
  have norm (b : B) : ‖(M *ᵥ z + c) b‖ ≤ exp (u+t+card B) := by
    have hs : ‖(M *ᵥ z) b‖ ≤ card B * exp (u+t) := by
      change ‖∑ j, M b j * z j‖ ≤ _
      have hj (j) : ‖M b j * z j‖ ≤ exp (u+t) := by
        rw [norm_mul, Real.exp_add]
        exact mul_le_mul (hM b j) (hz j) (norm_nonneg _) (Real.exp_nonneg _)
      simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
    have hc' := (hc b).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right ht))
    refine (norm_add_le _ _).trans ((add_le_add hs hc').trans ?_)
    rw [Real.exp_add (u+t), mul_comm (exp (u+t))]
    simpa [add_mul] using mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (card B : ℝ)) (Real.exp_nonneg (u+t))
  have rr := r.recovers (by positivity) norm
  rw [show h + card B * (d : ℝ) * (u + card B) + card B * (d : ℝ) * t =
    h + card B * (d : ℝ) * (u+t+card B) by ring]
  by_cases hd : d = 0
  · obtain ⟨a, ha, he⟩ := rr
    refine ⟨a, ha, fun p hp => ?_⟩
    have g := he p hp
    rw [totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)] at g ⊢
    simpa only [eval_C] using g
  · obtain ⟨N, hN⟩ := r.inv_of_affine (by omega)
    have g := rr.affine N (-(N *ᵥ c))
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec,
      add_neg_cancel_right] at g
    exact g

end

/-! ## Grids -/

open Grid

theorem resolves_grid [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι]
    {z : B → ι → ℂ} {h : ℝ} (hz : ∀ b, Tame h (z b)) {d : ℕ} (hd : d < card ι) :
    Resolves d (card B * (((d : ℝ)+1) * (2*h+3))) (fun i : B → ι => fun b => z b (i b)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin (d+1)) ≤ card ι by rw [Fintype.card_fin]; exact hd)
  let u (b) := z b ∘ e
  have hu (b) : Tame h (u b) :=
    ⟨(hz b).nonneg, fun i => (hz b).norm_le (e i),
      fun i j ne => (hz b).sep (e i) (e j) (e.injective.ne ne)⟩
  apply Resolves.of_comp (fun i : B → Fin (d+1) => e ∘ i)
  intro t ht x hx
  refine ⟨fun i => eval x (mvL u i), ?_, ?_⟩
  · have g := sum_norm_eval_mvL hu ht hx
    rw [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      mul_add (card B : ℝ), ← mul_assoc _ (d : ℝ)] at g
    exact g
  · intro p hp
    have deg (b : B) : degreeOf b p < card (Fin (d+1)) := by
      rw [Fintype.card_fin]
      exact ((degreeOf_le_totalDegree p b).trans hp).trans_lt (Nat.lt_succ_self d)
    rw [← eval_mvL_interp (fun b => (hu b).injective) deg x]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end Compiler.Samples

namespace Grid

theorem exists_uniform_tame {K ι B : Type*} [NormedField K] [Finite ι] [Finite B]
    {z : B → ι → K} (hz : ∀ b, Function.Injective (z b)) :
    ∃ h : ℝ, ∀ b, Tame h (z b) := by
  obtain ⟨u, hu⟩ := (Set.finite_range (fun i : B × ι => ‖z i.1 i.2‖)).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range
    (fun i : B × ι × ι => -Real.log ‖z i.1 i.2.1 - z i.1 i.2.2‖)).bddAbove
  refine ⟨max 0 (max u v), fun b => ⟨le_max_left _ _, fun i => ?_, fun i j hij => ?_⟩⟩
  · refine le_trans ?_ (Real.add_one_le_exp _)
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact ((hu ⟨(b,i), rfl⟩).trans (le_max_left u v)).trans (le_max_right ..)
  · rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr
      (sub_ne_zero.mpr ((hz b).ne hij))), neg_le]
    exact ((hv ⟨(b,i,j), rfl⟩).trans (le_max_right u v)).trans (le_max_right ..)

theorem norm_natCast_sub_ge_one (i j : ℕ) (hij : i ≠ j) :
    1 ≤ ‖(i : ℂ) - j‖ := by
  rcases lt_or_gt_of_ne hij with lt|gt
  · rw [norm_sub_rev, ← Nat.cast_sub lt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt lt
  · rw [← Nat.cast_sub gt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt gt

theorem tame_natCast (n : ℕ) : Tame n (fun i : Fin n => (i.val : ℂ)) where
  nonneg := by positivity
  norm_le i := by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr i.isLt.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  sep i j h := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
    (norm_natCast_sub_ge_one _ _ (mt Fin.ext h))

/-- Unit grid in [0,1]. -/
def unitPoint (n : ℕ) (i : Fin n) : ℂ := (i.val : ℂ) / n

theorem unitPoint_norm {n : ℕ} (i : Fin n) : ‖unitPoint n i‖ ≤ 1 := by
  rw [unitPoint, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr i.isLt.le) (by positivity)

theorem unitPoint_tame (n : ℕ) : Tame n (unitPoint n) where
  nonneg := by positivity
  norm_le i := (unitPoint_norm i).trans (Real.one_le_exp (by positivity))
  sep i j h := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    rw [unitPoint, unitPoint, ← sub_div, norm_div, Complex.norm_natCast, Real.exp_neg,
      ← one_div]
    exact div_le_div₀ (norm_nonneg _) (norm_natCast_sub_ge_one _ _ (mt Fin.ext h)) hn
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end Grid

namespace Compiler.Samples
open Grid

variable {A B S T : Type}

/-- Lowering degree also lowers the allowed growth exponent at infinity;
re-interpolate on a unit grid. -/
theorem Resolves.lower [Fintype B] [Fintype S] {W : S → B → ℂ} {d D : ℕ} {h : ℝ}
    (r : Resolves D h W) (hd : d ≤ D) :
    Resolves d (h + card B * (((d : ℝ)+1) * (2*(d+1 : ℝ)+3))) W := by
  classical
  have rg := resolves_grid (B := B) (fun _ => unitPoint_tame (d+1))
    (d := d) (by simp)
  rw [Nat.cast_add, Nat.cast_one] at rg
  intro t ht x hx
  refine ((rg.recovers ht hx).trans (h' := h) (fun i => ?_)).mono le_rfl (by linarith)
  exact (r.recovers (x := fun b => unitPoint (d+1) (i b)) (t := 0) le_rfl
    (fun b => by rw [Real.exp_zero]; exact unitPoint_norm _)).mono hd (by simp)

/-! ## Covers -/

private theorem submodule_param [Fintype B] (V : Submodule ℂ (B → ℂ)) (d : ℕ)
    (h : Module.finrank ℂ V ≤ d) :
    ∃ M : Matrix B (Fin d) ℂ, ∀ x ∈ V, ∃ y, M *ᵥ y = x := by
  let e := (Module.finBasis ℂ V).equivFun
  let p : (Fin d → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  refine ⟨LinearMap.toMatrix' (V.subtype.comp (e.symm.toLinearMap.comp p)), ?_⟩
  intro x hx
  let y := Function.extend (Fin.castLE h) (e ⟨x,hx⟩) (fun _ => 0)
  refine ⟨y, ?_⟩
  have py : p y = e ⟨x,hx⟩ := funext fun i =>
    (Fin.castLE_injective h).extend_apply (e ⟨x,hx⟩) (fun _ => 0) i
  rw [LinearMap.toMatrix'_mulVec]
  change (e.symm (p y) : B → ℂ) = x
  rw [py, e.symm_apply_apply]

variable {G : Type} {W : S → B → ℂ} {d : ℕ} {g : ℝ}

/-- Cover by translates of low-dimensional submodules. -/
theorem covered_of_submodules [Fintype B] [Fintype G]
    (V : G → Submodule ℂ (B → ℂ)) (c : G → B → ℂ)
    (h : ∀ j, Module.finrank ℂ (V j) ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j, W i - c j ∈ V j) :
    Covered d g W := by
  choose M hM using (fun j => submodule_param (V j) d (h j))
  refine ⟨G, inferInstance, count, M, c, fun i => ?_⟩
  obtain ⟨j, hj⟩ := cover i
  obtain ⟨y, hy⟩ := hM j _ hj
  exact ⟨j, y, (sub_eq_iff_eq_add.mp hy.symm)⟩

theorem covered_of_rank [Fintype B] [Fintype G] [Fintype A]
    (M : G → Matrix B A ℂ) (c : G → B → ℂ)
    (h : ∀ j, (M j).rank ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j x, W i = M j *ᵥ x + c j) :
    Covered d g W := by
  apply covered_of_submodules (fun j => (M j).mulVecLin.range) c h count
  intro i
  obtain ⟨j, x, hx⟩ := cover i
  exact ⟨j, x, (sub_eq_iff_eq_add.mpr hx).symm⟩

theorem Covered.mono [Fintype B] (r : Covered d g W) {d' : ℕ} {g' : ℝ}
    (hd : d ≤ d') (hg : g ≤ g') :
    Covered d' g' W := by
  obtain ⟨G, f, count, M, c, cover⟩ := r
  refine covered_of_rank M c (fun j => ?_) (count.trans hg) cover
  exact le_trans (by simpa using Matrix.rank_le_card_width (M j)) hd

theorem Covered.comp (r : Covered d g W) (f : T → S) :
    Covered d g (W ∘ f) := by
  obtain ⟨G, fin, count, M, c, cover⟩ := r
  exact ⟨G, fin, count, M, c, fun i => cover (f i)⟩

theorem covered_of_hyperplanes [Fintype B]
    (f : B → ℂ) (hf : f ≠ 0) (vals : Finset ℂ) (count : (vals.card : ℝ) ≤ g)
    (cover : ∀ i, f ⬝ᵥ W i ∈ vals) :
    Covered (card B - 1) g W := by
  classical
  let L := dotProductBilin ℂ ℂ f
  have surj : Function.Surjective L := by
    intro x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    refine ⟨Pi.single i (x / f i), ?_⟩
    change f ⬝ᵥ _ = x
    rw [dotProduct_single, mul_div_cancel₀]
    exact hi
  choose c hc using surj
  refine covered_of_submodules (fun _ : vals => L.ker) (fun x => c x) (fun _ => ?_)
    (by simpa using count) (fun i => ⟨⟨L (W i), cover i⟩, ?_⟩)
  · have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from fun x => ⟨c x, hc x⟩), finrank_top, Module.finrank_self,
      Module.finrank_pi] at h
    omega
  · change L (W i - c (L (W i))) = 0
    rw [map_sub, hc, sub_self]

end Compiler.Samples
end OAI.NumberTheory.Transcendence
