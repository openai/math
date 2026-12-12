module

public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Branch
import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Slice
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.General
import Mathlib.Topology.Algebra.MvPolynomial

namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open Real Metric Filter MvPolynomial
open PeriodRelations.Specialization.Polydisc
open OAI.NumberTheory.Transcendence.Arith Dioph
open scoped Topology

variable {m : ℕ}

lemma dense : Dense {a : Fin m → ℂ | AlgebraicIndependent ℚ a} := by
  obtain ⟨E,count,ne,h⟩ := MumfordTate.Spec.Most.ai (r := m)
  exact (MumfordTate.Spec.dense_avoid count ne).mono (fun _ ha ↦ h _ ha)

variable {P : MvPolynomial (Fin m) ℤ} {a : Fin m → ℂ}

lemma ic_inj : Function.Injective ic := FaithfulSMul.algebraMap_injective ℤ ℂ

-- Large-box log sup in bits is at least radius in bits times degree:
-- take top coefficient on each ray. These bound the top homogeneous
-- part throughout the unit disk, where integrality takes over.
open Shared.LinearNormalization in
lemma outer_degree {b A : ℝ} (h : Bound ic P 0 b A) (ne : P ≠ 0) :
    b * P.totalDegree ≤ A := by
  classical
  have deg : (map ic P).totalDegree = P.totalDegree := by
    rw [totalDegree, support_map_of_injective P ic_inj]; rfl
  have comp (n) : homogeneousComponent n (map ic P) =
      map ic (homogeneousComponent n P) := by
    ext
    simp [coeff_map, coeff_homogeneousComponent, apply_ite ic]
  refine sub_nonneg.mp (Bound.small_int_nonneg ?_ (topComponent_ne_zero ne))
  intro v hv
  have vb (i) : ‖v i‖ ≤ 1 := by simpa using hv i
  have c := (h.on_ray vb).coeff P.totalDegree
  have ray_eq : ray ic 0 v P = line (map ic P) 0 v :=
    (ray_map ic (RingHom.id ℂ) 0 v P).symm
  have top := coeff_line_totalDegree (map ic P) (0 : Fin m → ℂ) v
  rw [deg, comp, eval_map] at top
  rw [ray_eq, top] at c
  exact c

lemma point {r R A : ℝ} {x} (hr : bit(r) < R)
    (hx : Disc a r x) (high : bit(A) < ‖eval₂Hom ic x P‖) :
    ∃ y ∈ ball a R, AlgebraicIndependent ℚ y ∧ log 2 * A ≤ log ‖aeval y P‖ := by
  have cont : Continuous (fun z : Fin m → ℂ ↦ ‖aeval z P‖) := by
    simpa only [eval_map] using! (map ic P).continuous_eval.norm
  have op : IsOpen (ball a R ∩ {z | bit(A) < ‖aeval z P‖}) :=
    isOpen_ball.inter (isOpen_lt continuous_const cont)
  have dist : dist x a ≤ bit(r) :=
    (dist_pi_le_iff (bit_pos _).le).mpr fun i ↦ by rw [dist_eq_norm]; exact hx i
  obtain ⟨y,⟨hy,b⟩,ind⟩ := dense.inter_open_nonempty _ op ⟨x,dist.trans_lt hr,high⟩
  refine ⟨y,hy,ind,?_⟩
  rw [mul_comm, ← log_rpow zero_lt_two]
  exact log_le_log (bit_pos _) (le_of_lt b)

lemma budget {A d ρ u v W D : ℝ}
    (ha : 0 ≤ A) (large : 32 * d ≤ A)
    (p : 0 ≤ ρ) (q : ρ ≤ 1/2) (loss : ρ * (W/D) ≤ 1/8)
    (hu : log 2 * (-(A*W/D)) ≤ u) (hv : log 2 * (A/2) ≤ v) :
    d ≤ ρ * u + (1 - ρ) * v := by
  calc
    _ ≤ A * (1/32) := by linarith
    _ ≤ A * (log 2 * ((1-ρ)/2 - ρ * (W/D))) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have b : 1/8 ≤ (1-ρ)/2 - ρ * (W/D) := by linarith
      exact le_trans (by norm_num) (mul_le_mul le_log2 b (by norm_num) log2_pos.le)
    _ = ρ * (log 2 * (-(A*W/D))) + (1 - ρ) * (log 2 * (A/2)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu p)
      (mul_le_mul_of_nonneg_left hv (by linarith))

noncomputable def outer := bit(32) + 1

-- Contradiction to ExtractIn yields the two points
lemma weighted {D W r ρ : ℝ}
    (hd : 1 ≤ D)
    (denial : ∀ A, 1 ≤ A → ∀ P, ¬ ExtractIn D 1 W A a P)
    (hr : bit(-W) < r)
    (p : 0 ≤ ρ) (q : ρ ≤ 1/2) (loss : ρ * (W/D) ≤ 1/8) :
    Test a r outer ρ := by
  have big : bit(32) < outer := lt_add_one _
  intro P ne
  by_cases deg : P.totalDegree = 0
  · -- constants
    obtain ⟨u,um,ui⟩ := dense.inter_open_nonempty (ball a r)
      isOpen_ball ⟨a, mem_ball_self ((bit_pos _).trans hr)⟩
    obtain ⟨v,vm,vi⟩ := dense.inter_open_nonempty (ball (0 : Fin m → ℂ) outer)
      isOpen_ball ⟨0, mem_ball_self ((bit_pos _).trans big)⟩
    refine ⟨u,um,ui,v,vm,vi,?_⟩
    rw [deg, Nat.cast_zero]
    rw [totalDegree_eq_zero_iff_eq_C] at deg
    rw [deg] at ne ⊢
    rw [aeval_C, aeval_C, ← add_mul, add_sub_cancel, one_mul, eq_intCast, Complex.norm_intCast]
    apply log_nonneg
    have cn : (AddMonoidAlgebra.coeff P) 0 ≠ 0 := fun e ↦ ne (by rw [e, map_zero])
    exact_mod_cast Int.one_le_abs cn
  obtain ⟨A,hA⟩ := exists_sharp ic_inj ne 0 32
  have large := outer_degree hA.bound ne
  have dpos : (1:ℝ) ≤ P.totalDegree := Nat.one_le_cast.mpr (by omega)
  have a1 : 1 ≤ A := by linarith
  have apos := zero_le_one.trans a1
  have tiny : ¬Bound ic P a (-W) (-(A*W/D)) := by
    intro t
    have le := le_mul_of_one_le_left apos hd
    apply denial A a1 P
    exact ⟨ne, by linarith,
      (hA.bound.sub (by norm_num)).mono (by simpa), t⟩
  unfold Bound at tiny
  push Not at tiny
  obtain ⟨u₀,ud,uh⟩ := tiny
  obtain ⟨u,um,ui,cost⟩ := point hr ud uh
  obtain ⟨v₀,vd,vh⟩ := hA.attain
  have lt : bit(A/2) < bit(A) :=
    rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨v,vm,vi,income⟩ := point big vd (lt.trans_le vh)
  exact ⟨u,um,ui,v,vm,vi,budget apos large p q loss cost income⟩

lemma bit_lt {M T : ℝ} (ht : 0 ≤ T) (h : 2*M < T) : bit(-T) < exp (-M) := by
  rw [rpow_def_of_pos zero_lt_two, exp_lt_exp, mul_neg, neg_lt_neg_iff]
  exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right le_log2 ht)

lemma deny {d M D W : ℝ}
    (h : Gap a d M)
    (hd : 1000 ≤ D) (hm : m ≤ D)
    (cost : extCost D m ≤ d)
    (m1 : 1 ≤ M) (room : 2*M*d < W)
    (short : Short M a) :
    ∀ A, 1 ≤ A → ∀ P, ¬ ExtractIn D 1 W A a P := by
  have pos : 0 < extCost D m := by unfold extCost; positivity
  have hi : 2*M < W/extCost D m := (lt_div_iff₀ pos).mpr
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left cost (by positivity)) room)
  have rate : M ≤ W/extCost D m := by linarith
  have low : extCost D m ≤ W := by
    have v := (le_div_iff₀ pos).mp (m1.trans rate)
    rwa [one_mul] at v
  intro A hA P hp
  obtain ⟨Q,e⟩ := extract (n := m) hd (by simp) (by simpa) le_rfl hA (by simpa)
    (short.mono rate) hp
  have ne : Q ≠ 0 := fun z ↦ e.pos.ne' (by rw [z, totalDegree_zero])
  have fit : Fits d Q := by
    refine ⟨e.degree.trans cost, fun j ↦ ?_⟩
    have c := e.unit.coeff j
    rw [mul_one] at c
    rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs] at c
    exact (c.trans (two_pow_le _ pos.le)).trans (exp_le_exp.mpr cost)
  exact (h ne fit).not_gt (e.center.trans_lt
    (bit_lt ((zero_le_one.trans m1).trans rate) hi))

-- Explicit choices at scale k and thickness ξ:
-- W = k^(1+5ξ) and D = k^(8ξ). This makes ρ W / D tend to zero,
-- while (if ξ is small enough) extraction cost stays below k^s.
variable {s ξ : ℝ}

lemma ev_short (a : Fin m → ℂ) (hs : 0 < s) :
    ∀ᶠ k in atTop, Short (amp k s) a := by
  unfold Short
  rw [eventually_all]
  intro i
  filter_upwards [amp_large (2 * ‖a i‖) _ hs] with k hk
  exact le_trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    (le_two_pow (norm_nonneg _) hk)

lemma ev_deny (h : RecurrentGap a s) (p : 0 < ξ)
    (cost : 8*ξ * (1000:ℝ)^(m+1) ≤ s) :
    ∀ᶠ k in atTop, Gap a (amp k s) (amp k (1-s)) →
      ∀ A, 1 ≤ A → ∀ P, ¬ ExtractIn (amp k (8*ξ)) 1 (amp k (1+5*ξ)) A a P := by
  have pd : 0 < 8*ξ := by positivity
  have ps : 0 < 1-s := by linarith [h.small]
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large 1000 _ pd,
    amp_large m _ pd,
    amp_large 1 _ ps,
    amp_lt 2 (1-s+s) (1+5*ξ) (by linarith),
    ev_short a ps]
    with k hk d m' m1 room short gap
  rw [← amp_mul hk, ← mul_assoc] at room
  refine deny gap d m' ?_ m1 room short
  rw [extCost, amp, ← rpow_mul (Nat.cast_nonneg k)]
  exact amp_mono hk cost

lemma reaches (h : RecurrentGap a s) : Reaches a s outer := by
  have ev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 8*ξ * (1000:ℝ)^(m+1) ≤ s :=
    (tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.const_mul (8:ℝ)).mul_const _)).eventually
      (ge_mem_nhds (by simpa using h.pos))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)), ev] with ξ ⟨p,q⟩ cost
  filter_upwards [
    eventually_ge_atTop 1, ev_deny h p cost,
    amp_large 1 (8*ξ) (by positivity),
    amp_lt 2 (1+4*ξ) (1+5*ξ) (by linarith),
    amp_lt 2 (-(1-ξ)) 0 (by linarith),
    amp_lt 8 (-(1-ξ) + (1+5*ξ)) (8*ξ) (by linarith)]
    with k hk denial d fits half loss gap
  refine weighted d (denial gap) (bit_lt amp_nonneg fits) amp_nonneg ?_ ?_
  · rw [show amp k 0 = 1 from rpow_zero _] at half
    linarith only [half]
  · rw [← mul_div_assoc, amp_mul hk, div_le_iff₀ (amp_pos hk)]
    linarith only [loss]

public theorem Sheets.of_estimates : Sheets := by
  constructor
  intro ι _ x i ht
  obtain ⟨m,idx,s,hi,h⟩ := exists_maximalGap x i ht
  exact ⟨m,idx,hi,h.family
    (le_add_of_nonneg_left (bit_pos 32).le) (reaches h.toRecurrentGap)⟩

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap
