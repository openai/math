module

public import OAI.NumberTheory.RankCircuits.Frames.Cast
public import OAI.NumberTheory.RankCircuits.SPD.Topology

/-!
# Integral minimum of a real form; primitive vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n]

/-- Coordinate ideal is the unit ideal, in Bézout form. -/
def Prim (x : n → ℤ) : Prop := ∃ u : n → ℤ, x ⬝ᵥ u = 1

theorem Prim.ne_zero {x : n → ℤ} (h : Prim x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨u,h⟩ := h; simp at h

theorem prim_smul_unique {x y : n → ℤ} (hx : Prim x) (hy : Prim y)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (e : a • x = b • y) :
    a = b ∧ x = y := by
  have dvd (x y : n → ℤ) (h : Prim x) (a b : ℤ) (e : a • x = b • y) : b ∣ a := by
    obtain ⟨u,hu⟩ := h
    have h' := congr($e ⬝ᵥ u)
    rw [smul_dotProduct, smul_dotProduct, hu, smul_eq_mul, smul_eq_mul, mul_one] at h'
    exact ⟨_,h'⟩
  have ab := le_antisymm (Int.le_of_dvd hb (dvd y x hy b a e.symm))
    (Int.le_of_dvd ha (dvd x y hx a b e))
  subst b
  exact ⟨rfl, smul_right_injective _ ha.ne' e⟩

theorem exists_prim {x : n → ℤ} (hx : x ≠ 0) :
    ∃ (y : n → ℤ) (d : ℤ), Prim y ∧ 0 < d ∧ x = d • y := by
  classical
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  obtain ⟨d,⟨hd,u,hu⟩,least⟩ := Int.exists_least_of_bdd
    (P := fun d => 0 < d ∧ ∃ u, x ⬝ᵥ u = d)
    ⟨0,fun _ h => h.1.le⟩
    ⟨_,pos,x,rfl⟩
  let y := fun i => x i / d
  have e : x = d • y := by
    ext i
    have mod : x i % d ≤ 0 := by
      by_contra! h
      apply (Int.emod_lt_of_pos _ hd).not_ge
      refine least _ ⟨h, Pi.single i 1 - (y i) • u, ?_⟩
      rw [dotProduct_sub, dotProduct_smul, hu, dotProduct_single, Int.emod_def,
        smul_eq_mul, mul_comm _ d, mul_one]
    have r := le_antisymm mod (Int.emod_nonneg _ hd.ne')
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero r)).symm
  refine ⟨y,d,⟨u,?_⟩,hd,e⟩
  rw [e, smul_dotProduct, smul_eq_mul] at hu
  exact mul_left_cancel₀ hd.ne' (hu.trans (mul_one d).symm)

theorem sup_le_sqrt_dot (x : n → ℝ) : ‖x‖ ≤ √(x ⬝ᵥ x) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i * x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem sup_sq_le_dot (x : n → ℝ) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.sq_sqrt h]
  exact pow_le_pow_left₀ (norm_nonneg _) (sup_le_sqrt_dot x) _

theorem dot_le_sup_sq (x : n → ℝ) : x ⬝ᵥ x ≤ Fintype.card n * ‖x‖^2 := by
  rw [show Fintype.card n * ‖x‖^2 = ∑ _ : n, ‖x‖^2 by simp]
  apply Finset.sum_le_sum; intro i _
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _

theorem finite_z_sublevel (p : SPD n) (B : ℝ) :
    {x : n → ℤ | p.eval (zv x) ≤ B}.Finite := by
  classical
  have k := isCompact_closedBall (0 : n → ℝ) (√(Real.exp (dist p 1) * B))
  apply (closedEmbedding_zv.isCompact_preimage k).finite_of_discrete.subset
  intro x hx
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  apply (sup_le_sqrt_dot _).trans
  rw [← eval_one]
  exact Real.sqrt_le_sqrt ((p.eval_le 1 _).trans
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le))

/-- Squared first minimum of the marked lattice. -/
def minSq (p : SPD n) : ℝ := ⨅ x : {x : n → ℤ // x ≠ 0}, p.eval (zv x.1)

theorem minSq_le (p : SPD n) {x : n → ℤ} (hx : x ≠ 0) : minSq p ≤ p.eval (zv x) :=
  ciInf_le (f := fun x : {x : n → ℤ // x ≠ 0} => p.eval (zv x.1))
    ⟨0, Set.forall_mem_range.mpr (fun _ => p.eval_nonneg _)⟩ ⟨x,hx⟩

variable [Nonempty n]

theorem le_minSq (p : SPD n) {b : ℝ} (h : ∀ x, x ≠ 0 → b ≤ p.eval (zv x)) :
    b ≤ minSq p := by
  have : Nonempty {x : n → ℤ // x ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  exact le_ciInf fun x => h x x.property

theorem exists_prim_min (p : SPD n) : ∃ x, Prim x ∧ p.eval (zv x) = minSq p := by
  let s := {x | p.eval (zv x) ≤ p.eval (zv 1)} ∩ {x | x ≠ 0}
  obtain ⟨v,⟨hv,hv0⟩,h⟩ := Set.exists_min_image s (fun x => p.eval (zv x))
    ((finite_z_sublevel p _).inter_of_left _) ⟨1, by simp, by simp⟩
  have b : p.eval (zv v) ≤ minSq p := by
    apply le_minSq
    intro x hx
    rcases le_total (p.eval (zv x)) (p.eval (zv 1)) with le|le
    · exact h x ⟨le,hx⟩
    · exact le_trans hv le
  obtain ⟨x,d,hx,hd,rfl⟩ := exists_prim hv0
  refine ⟨x,hx, le_antisymm (le_trans ?_ b) (minSq_le p hx.ne_zero)⟩
  rw [zv_zsmul, eval_smul]
  exact le_mul_of_one_le_left (p.eval_nonneg _) (one_le_pow₀ (by exact_mod_cast hd))

theorem minSq_pos (p : SPD n) : 0 < minSq p := by
  obtain ⟨x,hx,e⟩ := exists_prim_min p
  exact e ▸ p.eval_pos ((zv_eq_zero _).not.mpr hx.ne_zero)

variable [DecidableEq n]

private theorem minSq_le_pull (p : SPD n) (g : GL n ℤ) :
    minSq p ≤ minSq (p.pull (zg g)) := by
  apply le_minSq
  intro x hx
  rw [eval_pull, val_zg, ← zv_mulVec]
  apply minSq_le
  intro e
  apply hx
  have h := congr(g⁻¹.val *ᵥ $e)
  rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h

@[simp] theorem minSq_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq (p.pull (zg g)) = minSq p := by
  refine le_antisymm ?_ (minSq_le_pull p g)
  simpa using minSq_le_pull (p.pull (zg g)) g⁻¹

@[simp] theorem minSq_inv_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq ((p.pull (zg g))⁻¹) = minSq (p⁻¹) := by
  rw [inv_pull, ← map_inv, ← zg_star, minSq_pull_zg]

section
omit [DecidableEq n]

variable {m : Type*} [Fintype m] [Nonempty m]

omit [Nonempty n] in
private theorem minSq_le_relabel (p : SPD n) (e : n ≃ m) :
    minSq p ≤ minSq (p.relabel e) := by
  apply le_minSq
  intro x hx
  rw [eval_relabel]
  refine minSq_le p (x := x ∘ e) ?_
  exact fun h => hx (funext fun j => by simpa using congrFun h (e.symm j))

theorem minSq_relabel (p : SPD n) (e : n ≃ m) :
    minSq (p.relabel e) = minSq p := by
  refine le_antisymm ?_ (minSq_le_relabel p e)
  simpa using minSq_le_relabel (p.relabel e) e.symm

omit [Nonempty m] in
theorem minSq_le_first (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.first := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (zv x) (0 : m → ℝ) = zv (Sum.elim x 0) := by simp
  rw [eval_first, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inl i)))

omit [Nonempty n] in
theorem minSq_le_second (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.second := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (0 : n → ℝ) (zv x) = zv (Sum.elim 0 x) := by simp
  rw [eval_second, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inr i)))

end

end OAI.NumberTheory.RankCircuits.Frames
