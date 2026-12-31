module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.CR.Step
public import OAI.NumberTheory.Langlands.BenchNear
public import OAI.NumberTheory.Langlands.Euler.Poly.PolyLimit
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Uniform line estimates for a benchmark
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
open Lab Euler Filter Topology
open scoped NNRat
variable {C : TriCat} {ι : Type} {L : Lab ι} {P : L.Chart C}
  {z : ι → ℂ} {D : ℕ}
open scoped CoeffNorm
open Complex (I)

public lemma norm_line [Price.InitialAPI] (D : ℕ) {m : ℝ} (mp : 0 < m) :
    ∃ K, 0 < K ∧ ∀ {C : TriCat} {ι : Type} {L : Lab ι} {P : L.Chart C}
      (_ : P.Bench D) {z v}, z ∈ L.tube → L.FitsC v (m • im z) → ∀ X,
      ‖P.line z v X‖ ≤ K * (P.price z).mass X := by
  obtain ⟨K, kp, est⟩ := Poly.norm_le_disk D 0 (1 / (4*m)) (by positivity)
  refine ⟨K * Real.exp (8*D*(1/2 : ℝ)), by positivity, ?_⟩
  intro C ι L P b z v hz hv X
  rw [mul_assoc]
  apply est _ (b.degree_line ..)
  intro a ha
  rw [sub_zero] at ha
  have fits : L.FitsC (a • v) ((1/2 : ℝ) • im z) := by
    have w := hv.csmul ha.le
    rwa [smul_smul, show 2 * (1 / (4*m)) * m = 1/2 by field_simp; norm_num] at w
  rw [b.line_eval (fits.tube hz (by norm_num))]
  exact ((P.price _).norm_Z_le_mass X).trans
    ((b.close hz (by norm_num) le_rfl (by simpa using fits)).mass X)

private lemma cr_poly {p : Polynomial ℂ} (hp : p.natDegree ≤ D) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖p.eval (I*a) - p.eval 0 - I*(p.eval a - p.eval 0)‖ ≤
      2 * (Poly.lipCost D 1 * ‖p‖ * ‖a‖ ^ 2) := by
  let t (x : ℂ) := p.eval x - p.eval 0 - p.derivative.eval 0 * x
  have step (x : ℂ) (hx : ‖x‖ = ‖a‖) :
      ‖t x‖ ≤ Poly.lipCost D 1 * ‖p‖ * ‖a‖ ^ 2 := by
    simpa only [sub_zero, hx] using
      Poly.norm_eval_remainder hp (a := 0) (by simp) (hx.le.trans ha)
  rw [show _ - I*(p.eval a - p.eval 0) = t (I*a) - I*t a by unfold t; ring, two_mul]
  refine (norm_sub_le ..).trans (add_le_add (step _ (by simp)) ?_)
  rw [norm_mul, Complex.norm_I, one_mul]
  exact step _ rfl

public lemma bench_cr [Price.InitialAPI] (b : P.Bench D) (hz : z ∈ L.tube) (q : ι → ℝ) :
    ∃ M, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      CR (P.price z) (P.price (z - t • rc q)) (P.price (z - t • ic q)) (M*t) := by
  let v := -rc q
  obtain ⟨m, mp, fits⟩ := (mem_tube.mp hz).exists_fitsC v
  obtain ⟨K, kp, hm⟩ := norm_line D mp
  have kp' := Poly.lipCost_pos D 1
  let M := 1 + 8*D*2*m + 2*Poly.lipCost D 1*K
  have ml : 1 ≤ M := by
    unfold M
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have mp' : 0 < M := one_pos.trans_le ml
  refine ⟨M, mp', ?_⟩
  have e (c : ℝ) {d : ℝ} (dp : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), c*t ≤ d := by
    apply mem_nhdsWithin_of_mem_nhds
    exact ((continuous_id.tendsto (0 : ℝ)).const_mul c).eventually (ge_mem_nhds (by simpa))
  filter_upwards [eventually_mem_nhdsWithin, e M (show 0 < 1/1000 by norm_num),
    e (2*m) (show 0 < 1/2 by norm_num)] with t tp small ht
  change 0 < t at tp
  have t1 : t ≤ 1 := (le_mul_of_one_le_left tp.le ml).trans (small.trans (by norm_num))
  let a : ℂ := t
  have an : ‖a‖ = t := Complex.norm_of_nonneg tp.le
  have ain : ‖I*a‖ = t := by simp [an]
  have ft (x : ℂ) (hx : ‖x‖ ≤ t) : L.FitsC (x • v) ((2*m*t) • im z) := by
    rw [mul_right_comm, mul_smul]
    exact fits.csmul hx
  have ev (X) (x : ℂ) (hx : ‖x‖ ≤ t) :
      (P.price (z+x • v)).Z X = (P.line z v X).eval x :=
    (b.line_eval ((ft x hx).tube hz (ht.trans_lt (by norm_num))) X).symm
  have ez (X) : (P.price z).Z X = (P.line z v X).eval 0 := by
    simpa using ev X 0 (by simpa using tp.le)
  have disp (x : ℂ) (hx : ‖x‖ = t) :
      (P.price z).Disp (P.price (z+x • v)) (M*t) := by
    apply (b.close hz (by positivity) ht (by simpa using ft x hx.le)).disp.mono
    unfold M
    linear_combination tp.le + 2*t*K*kp'.le
  have cost : 2*Poly.lipCost D 1*K ≤ M := le_add_of_nonneg_left (by positivity)
  rw [show z - t • rc q = z + a • v by simp [v, a, sub_eq_add_neg],
    show z - t • ic q = z + (I*a) • v by
      rw [mul_comm, mul_smul]
      change _ = z + (t:ℂ) • (I • -rc q)
      rw [smul_neg, smul_neg, Complex.coe_smul, sub_eq_add_neg]; rfl]
  refine ⟨by positivity, small, disp _ an, disp _ ain, fun X => ?_, fun X => ?_⟩
  · rw [ev X _ ain.le, ez]
    refine (Poly.norm_eval_sub (b.degree_line ..) (by simp) (ain.le.trans t1)).trans ?_
    rw [sub_zero, ain]
    have mn := (P.price z).mass_nonneg X
    linear_combination
      Poly.lipCost D 1*t*hm b hz fits X + (P.price z).mass X*t*cost +
      (P.price z).mass X*t*K*kp'.le
  · rw [ev X _ ain.le, ev X _ an.le, ez]
    refine (cr_poly (b.degree_line ..) (an.le.trans t1)).trans ?_
    rw [an]
    have mn := (P.price z).mass_nonneg X
    linear_combination
      2*Poly.lipCost D 1*t^2*hm b hz fits X + (P.price z).mass X*t^2*cost +
      M*(P.price z).mass X*t^2*ml

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
