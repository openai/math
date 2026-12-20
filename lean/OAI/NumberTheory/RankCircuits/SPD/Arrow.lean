module

public import OAI.NumberTheory.RankCircuits.SPD.Topology

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
open Real (exp)

omit [DecidableEq n] in
theorem vecMulVec_mulVec_real (x y z : n → ℝ) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext
  simp [vecMulVec_mulVec, mul_comm]

theorem rotate {x y : n → ℝ} (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ g : GL n ℝ, g.val *ᵥ x = y ∧ (1 : SPD n).pull g = 1 := by
  by_cases e : x = y
  · exact ⟨1, by simpa, by simp⟩
  let v := x - y
  have hv : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr e)
  let a := 2 / (v ⬝ᵥ v)
  let M := 1 - a • vecMulVec v v
  have haa : a * (v ⬝ᵥ v) = 2 := div_mul_cancel₀ _ hv
  have hM : M * M = 1 := by
    simp only [M, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
    rw [haa, two_smul]; simp
  have hvx : a * (v ⬝ᵥ x) = 1 := by
    have : v ⬝ᵥ v = 2 * (v ⬝ᵥ x) := by
      simp [v, dotProduct_sub, sub_dotProduct, h, dotProduct_comm y x]; ring
    rw [this] at haa
    linarith
  refine ⟨⟨M,M,hM,hM⟩, ?_, ?_⟩
  · change M *ᵥ x = y
    unfold M
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec_real, smul_smul, hvx, one_smul]
    simp [v]
  · have : Mᵀ = M := by simp [M, transpose_vecMulVec]
    exact SPD.ext (by simp [mat_pull, this, hM])

/-- Rotate a frame subject to one vector constraint. -/
theorem pull_of_eval {p q : SPD n} {x y : n → ℝ} (h : p.eval x = q.eval y) :
    ∃ g : GL n ℝ, q.pull g = p ∧ g.val *ᵥ x = y := by
  obtain ⟨a, rfl⟩ := p.exists_pull_one
  obtain ⟨b, rfl⟩ := q.exists_pull_one
  simp only [eval_pull, eval_one] at h
  obtain ⟨k,d,e⟩ := rotate h
  refine ⟨b⁻¹ * (k * a), ?_, ?_⟩
  · rw [pull_pull, mul_inv_cancel_left, ← pull_pull, e]
  · rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, d, mulVec_mulVec,
      Units.inv_mul, one_mulVec]

variable (p : SPD n)

theorem exists_frame_axis {x : n → ℝ} (hx : x ≠ 0) :
    ∃ (g : GL n ℝ) (i : n) (a : ℝ), p = flat g 0 ∧ a ≠ 0 ∧
      g.val *ᵥ x = Pi.single i a := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp hx
  have hp := p.eval_pos hx
  obtain ⟨g,e,d⟩ := pull_of_eval (show p.eval x =
      (1 : SPD n).eval (Pi.single i √(p.eval x)) by simp [← sq, hp.le])
  exact ⟨g,i,_, by simp [flat_zero,e], by positivity,d⟩

omit [DecidableEq n] in
def arrowMat (x : n → ℝ) (t : ℝ) : Matrix n n ℝ :=
  p.mat + ((exp t - 1) / p.eval x) • vecMulVec (p.mat *ᵥ x) (p.mat *ᵥ x)

theorem arrowMat_pull (g : GL n ℝ) (x : n → ℝ) (t : ℝ) :
    (p.pull g).arrowMat x t = g.valᵀ * p.arrowMat (g.val *ᵥ x) t * g.val := by
  simp only [arrowMat, mat_pull, eval_pull, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_mulVec, ← mulVec_transpose]

theorem arrowMat_diagE (u : n → ℝ) (i : n) {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    (diagE u).arrowMat (Pi.single i a) t = (diagE (u + Pi.single i t)).mat := by
  have hv : (diagE u).mat *ᵥ Pi.single i a = Pi.single i (exp (u i) * a) := by
    ext j
    simp only [mat_diagE, mulVec_diagonal]
    by_cases e : j = i <;> simp [e]
  rw [arrowMat, eval, hv]
  ext j k
  by_cases ej : j = i <;> by_cases ek : k = i <;>
    simp [vecMulVec, ej, ek, mat_diagE, diagonal_apply]
  · rw [Real.exp_add]; field_simp; ring
  · simp [Ne.symm ek]

theorem arrowMat_flat (g : GL n ℝ) (u : n → ℝ) {x : n → ℝ} {i : n} {a : ℝ} (ha : a ≠ 0)
    (e : g.val *ᵥ x = Pi.single i a) (t : ℝ) :
    (flat g u).arrowMat x t = (flat g (u + Pi.single i t)).mat := by
  rw [flat, arrowMat_pull, e, arrowMat_diagE _ _ ha]
  rfl

omit [DecidableEq n] in
theorem posDef_arrowMat (x : n → ℝ) (t : ℝ) : (p.arrowMat x t).PosDef := by
    classical
    by_cases z : x = 0
    · simpa [z, arrowMat] using p.posDef
    obtain ⟨g,i,a,h,ha,e⟩ := p.exists_frame_axis z
    rw [h, arrowMat_flat g _ ha e]
    exact posDef _

section
omit [DecidableEq n]

/-- Flow increasing log-size along `x` by `t`, holding fixed its orthogonal complement. -/
def arrow (x : n → ℝ) (t : ℝ) : SPD n :=
  ⟨p.arrowMat x t, p.posDef_arrowMat x t⟩

theorem mat_arrow (x : n → ℝ) (t : ℝ) :
    (p.arrow x t).mat =
      p.mat + ((exp t - 1) / p.eval x) • vecMulVec (p.mat *ᵥ x) (p.mat *ᵥ x) := rfl

@[simp] theorem arrow_zero (x : n → ℝ) : p.arrow x 0 = p :=
  SPD.ext (by simp [mat_arrow])

@[simp] theorem arrow_zero_left (t : ℝ) : p.arrow 0 t = p :=
  SPD.ext (by simp [mat_arrow])

theorem eval_arrow (x y : n → ℝ) (t : ℝ) :
    (p.arrow x t).eval y =
      p.eval y + (exp t - 1) / p.eval x * (y ⬝ᵥ p.mat *ᵥ x)^2 := by
  rw [eval, mat_arrow, add_mulVec, dotProduct_add, smul_mulVec, vecMulVec_mulVec_real,
    dotProduct_smul, dotProduct_smul, dotProduct_comm _ y]
  simp [eval, sq]

theorem mulVec_arrow_self (x : n → ℝ) (t : ℝ) :
    (p.arrow x t).mat *ᵥ x = exp t • p.mat *ᵥ x := by
  by_cases z : x = 0
  · simp [z]
  rw [mat_arrow, add_mulVec, smul_mulVec, vecMulVec_mulVec_real, smul_smul,
    dotProduct_comm, ← eval, div_mul_cancel₀ _ (p.eval_pos z).ne']
  rw [sub_smul, one_smul]; abel

theorem eval_arrow_self (x : n → ℝ) (t : ℝ) :
    (p.arrow x t).eval x = exp t * p.eval x := by
  rw [eval, mulVec_arrow_self, dotProduct_smul]; rfl

theorem arrow_smul {c : ℝ} (hc : c ≠ 0) (x : n → ℝ) (t : ℝ) :
    p.arrow (c • x) t = p.arrow x t := by
  apply ext_eval
  intro y
  rw [eval_arrow, eval_arrow, eval_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem arrow_scale (x : n → ℝ) (s t : ℝ) :
    (p.scale s).arrow x t = (p.arrow x t).scale s := by
  apply ext_eval
  intro y
  rw [eval_arrow, eval_scale, eval_scale, eval_scale, eval_arrow, mat_scale, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

end

theorem arrow_pull (g : GL n ℝ) (x : n → ℝ) (t : ℝ) :
    (p.pull g).arrow x t = (p.arrow (g.val *ᵥ x) t).pull g :=
  SPD.ext (arrowMat_pull ..)

theorem arrow_diagE (u : n → ℝ) (i : n) (t : ℝ) :
    (diagE u).arrow (Pi.single i 1) t = diagE (u + Pi.single i t) :=
  SPD.ext (arrowMat_diagE _ _ one_ne_zero _)

theorem arrow_flat (g : GL n ℝ) (u : n → ℝ) {x : n → ℝ} {i : n} {a : ℝ} (ha : a ≠ 0)
    (e : g.val *ᵥ x = Pi.single i a) (t : ℝ) :
    (flat g u).arrow x t = flat g (u + Pi.single i t) :=
  SPD.ext (arrowMat_flat _ _ ha e _)

omit [DecidableEq n] in
theorem arrow_add (x : n → ℝ) (s t : ℝ) :
    p.arrow x (s+t) = (p.arrow x s).arrow x t := by
  classical
  by_cases z : x = 0
  · simp [z]
  obtain ⟨g,i,a,rfl,ha,e⟩ := p.exists_frame_axis z
  simp [arrow_flat g _ ha e, Pi.single_add]

theorem chord_arrow (x : n → ℝ) (s t u : ℝ) :
    (p.arrow x s).chord (p.arrow x t) u = p.arrow x ((1-u)*s+u*t) := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨g,i,a,rfl,ha,e⟩ := p.exists_frame_axis z
  simp only [arrow_flat g _ ha e, chord_flat, zero_add]
  congr 1
  ext; simp [Pi.single_apply]; split <;> simp

theorem chord_arrow_right (x : n → ℝ) (s t : ℝ) :
    p.chord (p.arrow x s) t = p.arrow x (t*s) := by
  simpa using p.chord_arrow x 0 s t

variable {x : n → ℝ}

theorem logdet_arrow (hx : x ≠ 0) (t : ℝ) :
    (p.arrow x t).logdet = p.logdet + t := by
  obtain ⟨g,i,a,rfl,ha,e⟩ := p.exists_frame_axis hx
  simp [arrow_flat _ _ ha e, logdet_flat]

theorem dsq_arrow (hx : x ≠ 0) (s t : ℝ) :
    (p.arrow x s).dsq (p.arrow x t) = (t-s)^2 := by
  obtain ⟨g,i,a,rfl,ha,e⟩ := p.exists_frame_axis hx
  rw [arrow_flat _ _ ha e, arrow_flat _ _ ha e, dsq_flat, Finset.sum_eq_single i] <;> simp
  intro j hj; simp [hj]

theorem dsq_arrow_right (hx : x ≠ 0) (t : ℝ) :
    p.dsq (p.arrow x t) = t^2 := by simpa using p.dsq_arrow hx 0 t

theorem dist_arrow (hx : x ≠ 0) (s t : ℝ) :
    dist (p.arrow x s) (p.arrow x t) = |t-s| := by
  rw [dist_eq, dsq_arrow p hx, Real.sqrt_sq_eq_abs]

theorem dist_arrow_right (hx : x ≠ 0) (t : ℝ) :
    dist p (p.arrow x t) = |t| := by simpa using p.dist_arrow hx 0 t

open Filter Topology

theorem tendsto_arrow {α : Type*} {l : Filter α} {f : α → SPD n} {p : SPD n} {v : α → n → ℝ}
    {t : α → ℝ} {s : ℝ} (hx : x ≠ 0) (hf : Tendsto f l (𝓝 p)) (hv : Tendsto v l (𝓝 x))
    (ht : Tendsto t l (𝓝 s)) :
    Tendsto (fun a => (f a).arrow (v a) (t a)) l (𝓝 (p.arrow x s)) := by
  rw [← tendsto_mat_iff]
  have cont : ContinuousAt (fun a : SPD n × (n → ℝ) × ℝ =>
      (a.1.arrow a.2.1 a.2.2).mat) (p,x,s) := by
    have cont : Continuous (fun a : SPD n × (n → ℝ) × ℝ =>
        vecMulVec (a.1.mat *ᵥ a.2.1) (a.1.mat *ᵥ a.2.1)) :=
      continuous_matrix fun i j => by simp [vecMulVec]; fun_prop
    simp only [mat_arrow]
    apply ContinuousAt.add (by fun_prop)
    fun_prop (disch := exact (p.eval_pos hx).ne')
  exact cont.tendsto.comp (hf.prodMk_nhds (hv.prodMk_nhds ht))

@[fun_prop]
theorem continuous_arrow_const {α : Type*} [TopologicalSpace α]
    {f : α → SPD n} {t : α → ℝ} (x : n → ℝ)
    (hf : Continuous f) (ht : Continuous t) :
    Continuous fun i => (f i).arrow x (t i) := by
  by_cases z : x = 0
  · simp [z, hf]
  exact continuous_iff_continuousAt.mpr fun i =>
    tendsto_arrow z (hf.tendsto i) tendsto_const_nhds (ht.tendsto i)

end OAI.NumberTheory.RankCircuits.SPD
