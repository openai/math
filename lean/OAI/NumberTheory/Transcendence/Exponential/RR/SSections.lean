module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SProgram
public import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# Sections interpolating the scalar factorization

The section has columns indexed by input jets. Its first Taylor coefficients
are prescribed by the scalar; its tail at the first block is the response.
The whole continuation transforms by the same transition matrices as
the first factor of the port. Up to an explicit degree growth factor,
the sections inherit mild growth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox PowerSeries Filter Curves Kernel
open Real (exp log)
open scoped Kronecker Topology

section Taylor

variable {I J K : Type} {x : ℂ} {f g : ℂ → Matrix I J ℂ}

def Hol (x : ℂ) (f : ℂ → Matrix I J ℂ) : Prop :=
  ∀ i j, AnalyticAt ℂ (fun z => f z i j) x

def tc (x : ℂ) (r : ℕ) (f : ℂ → Matrix I J ℂ) : Matrix I J ℂ :=
  .of fun i j => coeff r (taylorSeries x (fun z => f z i j))

lemma Hol.congr (hf : Hol x f) (h : f =ᶠ[𝓝 x] g) : Hol x g :=
  fun i j => (hf i j).congr (h.mono fun z hz => by simp only [hz])

lemma Hol.const (A : Matrix I J ℂ) : Hol x (fun _ => A) :=
  fun _ _ => analyticAt_const

lemma Hol.mul [Fintype J] {g : ℂ → Matrix J K ℂ}
    (hf : Hol x f) (hg : Hol x g) : Hol x (fun z => f z * g z) :=
  analyticAt_matrix_mul _ _ hf hg

lemma Hol.sub (hf : Hol x f) (hg : Hol x g) : Hol x (fun z => f z - g z) :=
  fun i j => (hf i j).sub (hg i j)

lemma tc_apply (x r) (f : ℂ → Matrix I J ℂ) (i j) :
    tc x r f i j = coeff r (taylorSeries x (fun z => f z i j)) := rfl

lemma tc_sub (hf : Hol x f) (hg : Hol x g) (r : ℕ) :
    tc x r (fun z => f z - g z) = tc x r f - tc x r g := by
  ext i j
  simp only [tc_apply, Matrix.sub_apply]
  rw [taylorSeries_fun_sub (hf i j) (hg i j), map_sub]

lemma tc_left [Fintype I] (hf : Hol x f) (A : Matrix K I ℂ) (r : ℕ) :
    tc x r (fun z => A * f z) = A * tc x r f := by
  ext i j
  simp only [tc_apply, mul_apply]
  rw [taylorSeries_fun_sum, map_sum]
  · simp only [taylorSeries_const_mul, coeff_C_mul]
  · exact fun k _ => analyticAt_const.mul (hf k j)

lemma tc_right [Fintype J] (hf : Hol x f) (A : Matrix J K ℂ) (r : ℕ) :
    tc x r (fun z => f z * A) = tc x r f * A := by
  ext i j
  simp only [tc_apply, mul_apply]
  rw [taylorSeries_fun_sum, map_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (hf i k) analyticAt_const, taylorSeries_const, coeff_mul_C]
  · exact fun k _ => (hf i k).mul analyticAt_const

end Taylor

section Scalar

variable {k k' : Type*} [CommRing k] [CommRing k']

def toe (n : ℕ) (f : PowerSeries k) : Matrix (Fin n) (Fin n) k :=
  .of fun i j => coeff i.val (f * X ^ j.val)

lemma toe_mul (n) (f g : PowerSeries k) :
    toe n (f*g) = toe n f * toe n g := by
  ext i j
  rw [toe, of_apply, mul_assoc, coeff_mul_jet n]
  rfl

lemma toe_one (n) : toe n (1 : PowerSeries k) = 1 := by
  ext i j
  simp [toe, one_apply, coeff_X_pow, Fin.ext_iff]

lemma toe_map (n) (f : PowerSeries k) (σ : k →+* k') :
    toe n (PowerSeries.map σ f) = (toe n f).map σ := by
  ext i j
  simp [toe, coeff_mul_X_pow', apply_ite σ]

end Scalar

namespace Extension

variable {V H : Type} [Fintype V] [DecidableEq V] [Fintype H]
  {s : Scene} {P : ℝ} {F : Port V H ℂ} (e : Extension P s F)
  (n : ℕ) {y : U s.A}

def spread (p : πpath s.x y) : Matrix (V × s.Block) (H × Fin n) ℂ :=
  .of fun i j => e.val p i j.1 * ((y : ℂ) - s.x)^j.2.val

/-- The positive-degree section. -/
def wave (p : πpath s.x y) : Matrix (V × s.Block) (V × Fin n) ℂ :=
  e.spread n p * jetMat n F.b

lemma wave_transition (γ : πpath s.x s.x) (p : πpath s.x y) :
    e.wave n (γ.trans p) = e.g γ * e.wave n p := by
  rw [wave, wave, ← Matrix.mul_assoc]
  congr 1
  ext i j
  simp [spread, e.transition, Matrix.mul_apply, Finset.sum_mul, mul_assoc]

private lemma hol_id (a : U s.A) :
    AnalyticAt ℂ (fun z => (toU s.A z : ℂ) - s.x) (a : ℂ) :=
  (analyticAt_id.fun_sub (analyticAt_const (v := (s.x : ℂ)))).congr
    ((eventually_coe_toU a).mono fun z hz => by simp only [hz, id_eq])

private lemma spread_hol (p : πpath s.x y) :
    Hol y (fun z => e.spread n (p.trans (direct y (toU s.A z)))) :=
  fun i j => (e.analytic p i j.1).mul ((hol_id y).pow j.2.val)

lemma wave_hol (p : πpath s.x y) :
    Hol y (fun z => e.wave n (p.trans (direct y (toU s.A z)))) :=
  (spread_hol e n p).mul (.const _)

def start (z : ℂ) : Matrix (V × s.Block) (V × Fin n) ℂ :=
  e.wave n (direct s.x (toU s.A z))

lemma start_hol : Hol s.x (e.start n) := by
  unfold start; simpa using e.wave_hol n (.refl s.x)

private lemma start_tc (r i j) :
    tc s.x r (e.start n) i j =
      ∑ h : H × Fin n, coeff r (e.A i h.1 * X ^ h.2.val) * jetMat n F.b h j := by
  have hs : Hol s.x (fun z => e.spread n (direct s.x (toU s.A z))) := by
    simpa using spread_hol e n (.refl s.x)
  have ha (i h) :
      AnalyticAt ℂ (fun z => e.val (direct s.x (toU s.A z)) i h) (s.x : ℂ) := by
    simpa using e.analytic (.refl s.x) i h
  have hi : taylorSeries s.x (fun z => (toU s.A z : ℂ) - s.x) = X := by
    rw [← taylorSeries_fun_sub_center s.x]
    exact taylorSeries_congr ((eventually_coe_toU s.x).mono fun z hz => by simp only [hz])
  unfold start wave
  rw [tc_right hs, mul_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [tc_apply, spread, of_apply]
  rw [taylorSeries_fun_mul (ha ..) ((hol_id s.x).fun_pow h.2.val), e.jet,
    taylorSeries_fun_pow (hol_id s.x), hi]

def spray (s : Scene) (d : PowerSeries ℂ) {l : ℕ} (r : Fin l) :
    Matrix s.Block (Fin l) ℂ :=
  .of fun b j => if b = s.first then toe l d r j else 0

lemma start_low (r : Fin n) :
    tc s.x r (e.start n) = dup V (spray s F.d r) := by
  ext ⟨i,b⟩ ⟨j,k⟩
  rw [start_tc]
  change (jetMat n e.A * jetMat n F.b) ((i,b),r) (j,k) = _
  rw [← jetMat_mul, jetMat_apply']
  by_cases h : i = j <;> by_cases h' : b = s.first <;>
    simp [e.diagonal, h, h', dup, one_apply, spray, toe]

lemma start_high {m : ℕ} (k : Fin m) (i j) :
    tc s.x (n+k.val) (e.start n) (i,s.first) j = F.rsp m n (i,k) j := by
  rw [start_tc, Port.rsp, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [coeff_mul_X_pow', ite_eq_left (by omega), e.top]
  rfl

lemma return_low (γ : πpath s.x s.x) (r : Fin n) (i j) :
    tc s.x r (fun z => e.wave n (γ.trans (direct s.x (toU s.A z)))) (i,s.first) j =
      (e.target γ ⊗ₖ toe n F.d) (i,r) j := by
  simp_rw [wave_transition]
  change tc _ _ (fun z => e.g γ * e.start n z) _ _ = _
  rw [tc_left (e.start_hol n), start_low, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp [dup, one_apply, spray, target]

lemma wave_small {R t d : ℝ} {c l : ℕ} {p : πpath s.x y}
    (hR : 1 ≤ R^c) (hF : LightArch P R c F) (hH : Charge H P)
    (ht : 0 ≤ t) (hp : Short (exp t) l p)
    (hd : 0 ≤ d) (hy : dist (y:ℂ) s.x ≤ exp d) :
    MatSmall (3 * ((P+n) * R^c) + √(√P) * (t+l) + n*d) (e.wave n p) := by
  have hs : MatSmall (P + √(√P) * (t+l) + n*d) (e.spread n p) := by
    intro i j
    rw [spread, of_apply, norm_mul, norm_pow, Real.exp_add]
    refine mul_le_mul (e.growth ht hp i j.1) ?_ (by positivity) (by positivity)
    rw [Real.exp_nat_mul]
    rw [dist_eq_norm] at hy
    exact (pow_le_pow_left₀ (norm_nonneg _) hy _).trans
      (pow_le_pow_right₀ (Real.one_le_exp hd) j.2.isLt.le)
  exact ((hH.product (.fin le_rfl)).mul hs (hF.jet_b (by linarith) n)).mono
    (by nlinarith [hH.nonneg])

end Extension
end OAI.NumberTheory.Transcendence.Exponential.RR.S
