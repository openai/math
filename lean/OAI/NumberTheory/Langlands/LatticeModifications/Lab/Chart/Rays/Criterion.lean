module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.FareUtil
import OAI.NumberTheory.Langlands.Euler.Poly.PolyLimit
import OAI.NumberTheory.Langlands.MassBasic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Testing benchmark estimates on rational rays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart
open _root_.Filter Topology

variable {ι : Type} {L : Lab ι} {C : TriCat.{0}}

/-- A criterion for `Bench` using vertical probe laws. -/
structure Rays (P : L.Chart C) (d : ℕ) : Prop where
  regular {z} : z ∈ L.tube → (P.price z).Regular
  cont : ContinuousOn P.price L.tube
  charge {z} (hz : z ∈ L.tube) (X) : (P.price z).Z X = MvPolynomial.eval (-z) (P.χ X)
  vertical (x u v) : L.Pos (qr u) → L.Pos (qr v) →
    ∃ k ≤ d, Probe.Vertical k (fun w =>
      P.price (rc (qr x) + ic (qr u) + w • rc (qr v)))

namespace Rays

open Langlands

variable {P : L.Chart C} {d : ℕ} (h : Rays P d)

include h in
private theorem degree [Finite ι] (X) : (P.χ X).totalDegree ≤ d := by
  have s : Function.Surjective (-LinearMap.id : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :=
    fun x => ⟨-x,by simp⟩
  apply (L.determining_qpos.affine 0 s).totalDegree_le
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  simp only [LinearMap.neg_apply, LinearMap.id_apply, zero_add]
  obtain ⟨k,hk,p⟩ := h.vertical 0 q q hq hq
  simp only [map_zero, zero_add] at p
  obtain ⟨f,hf⟩ := p.poly
  refine ⟨- ic (qr q), ?_⟩
  suffices Euler.line (- ic (qr q)) (- rc (qr q)) (P.χ X) = f X by
    rw [this]; exact (hf.deg X).trans hk
  apply Polynomial.eq_of_infinite_eval_eq
  apply (infinite_of_mem_nhds Complex.I
    (Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds (by simp : 0 < Complex.I.im)))).mono
  intro w (hw : w ∈ Price.uhp)
  have m : ic (qr q) + w • rc (qr q) ∈ L.tube := by
    rw [mem_tube, map_add, im_ic, im_smul, im_rc, re_rc, smul_zero, zero_add]
    exact hq.add (hq.smul hw)
  simp only [Set.mem_ofPred_eq, Euler.eval_line, smul_neg, ← neg_add,
    hf.eval hw, h.charge m]

include h in
private theorem approx [Finite ι] {z y} (hz : z ∈ L.ctube) (hy : L.NN y) :
    ∃ x v, Tendsto x atTop (𝓝 z) ∧ Tendsto v atTop (𝓝 y) ∧
      ∀ n : ℕ, x n ∈ L.tube ∧ L.Pos (v n) ∧
        ∃ k ≤ d, Probe.Vertical k (fun w => P.price (x n + w • rc (v n))) := by
  obtain ⟨q,hq,tq⟩ := mem_closure_iff_seq_limit.mp (dense_qr (re z))
  obtain ⟨r,hr,tr⟩ := mem_closure_iff_seq_limit.mp ((mem_ctube.mp hz).closure_qpos)
  obtain ⟨v,hv,tv⟩ := mem_closure_iff_seq_limit.mp hy.closure_qpos
  refine ⟨fun n => rc (q n) + ic (r n), v, ?_, tv, fun n => ?_⟩
  · rw [← rc_add_ic z]
    exact (continuous_rc.continuousAt.tendsto.comp tq).add
      (continuous_ic.continuousAt.tendsto.comp tr)
  · obtain ⟨a,ha⟩ := hq n
    obtain ⟨b,hb⟩ := (hr n).2
    obtain ⟨c,hc⟩ := (hv n).2
    refine ⟨?_,(hv n).1,?_⟩
    · simpa [mem_tube] using (hr n).1
    · dsimp only
      rw [← ha, ← hb, ← hc]
      exact h.vertical a b c (hb.symm ▸ (hr n).1) (hc.symm ▸ (hv n).1)

open Complex (I)

include h in
private theorem deriv_line {z v} {a : ℂ} (ha : z + a • v ∈ L.tube) (X) :
    deriv (fun w => (P.price (z + w • v)).Z X) a = (P.line (z + a • v) v X).coeff 1 := by
  have ds : HasDerivAt (fun w => w - a) 1 a := (hasDerivAt_id' _).sub_const _
  have e := ((P.line (z + a • v) v X).hasDerivAt 0).comp_of_eq a ds (sub_self _).symm
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Nat.cast_zero, zero_add, zero_add, mul_one, mul_one] at e
  refine (e.congr_of_eventuallyEq ?_).deriv
  have c : Continuous (fun w : ℂ => z + w • v) := by fun_prop
  filter_upwards [c.continuousAt.eventually (L.open_tube.mem_nhds ha)] with w hw
  dsimp only [Function.comp]
  rw [h.charge hw, line, Euler.eval_line, smul_neg, ← neg_add, sub_smul, add_assoc,
    add_sub_cancel]

private theorem up_disk {m : ℝ} {c z : ℂ} (hm : ‖z‖ ≤ m) {k : ℕ} (hk : k ≤ d)
    (hc : ‖c + I * k * z‖ ≤ k * m) : ‖c + I * d * z‖ ≤ d * m := by
  have dk : (0:ℝ) ≤ d - k := sub_nonneg.mpr (by exact_mod_cast hk)
  rw [show c + I * d * z = c + I * k * z + I * ↑((d:ℝ)-k) * z by push_cast; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg dk, one_mul]
  refine (add_le_add hc (mul_le_mul_of_nonneg_left hm dk)).trans ?_
  exact le_of_eq (by ring)

include h in
private theorem fare_lim {α} {l : Filter α} {f} {z} (hz : z ∈ L.tube)
    (tf : Tendsto f l (𝓝 z)) (X) :
    Tendsto (fun i => (P.price (f i)).fare X) l (𝓝 ((P.price z).fare X)) :=
  (Price.continuous_fare X).continuousAt.tendsto.comp
    ((h.cont.continuousAt (L.open_tube.mem_nhds hz)).tendsto.comp tf)

private theorem coeff_lim {α} {l : Filter α} {f g} {z v} (tf : Tendsto f l (𝓝 z))
    (tg : Tendsto g l (𝓝 v)) (X) :
    Tendsto (fun i => (P.line (f i) (g i) X).coeff 1) l (𝓝 ((P.line z v X).coeff 1)) := by
  apply Euler.Poly.tendsto_coeff (f := fun i => P.line (f i) (g i) X)
  refine Euler.Poly.tendsto_of_values (Euler.natDegree_line_le ..)
    (.of_forall fun _ => Euler.natDegree_line_le ..) _ Set.infinite_univ (fun w _ => ?_)
  simp only [line, Euler.eval_line]
  exact (P.χ X).continuous_eval.continuousAt.tendsto.comp
    (tf.neg.add (tg.neg.const_smul w))

variable [Finite ι]
include h

private theorem initial {z y} (hz : z ∈ L.tube) (hy : L.NN y) (le : L.Le y (im z)) (X) :
    ‖2 * (P.line z (rc y) X).coeff 1 + I * d * (P.price z).Z X‖ ≤ d * (P.price z).mass X := by
  have m : z - ic y ∈ L.ctube := by rwa [mem_ctube, map_sub, im_ic]
  obtain ⟨x,v,tx,tv,w⟩ := h.approx m hy
  have tq : Tendsto (fun n => rc (v n)) atTop (𝓝 (rc y)) :=
    continuous_rc.continuousAt.tendsto.comp tv
  have tr : Tendsto (fun n => x n + I • rc (v n)) atTop (𝓝 z) := by
    simpa [show I • rc y = ic y from rfl] using tx.add (tq.const_smul I)
  have f := h.fare_lim hz tr X
  refine le_of_tendsto_of_tendsto'
    (((coeff_lim (P := P) tr tq X).const_mul 2).add
      (f.fare_Z.const_mul (I * d))).norm (f.fare_m.const_mul (d:ℝ)) (fun n => ?_)
  obtain ⟨hx,hv,k,hk,p⟩ := w n
  have mem : x n + I • rc (v n) ∈ L.tube := by
    rw [mem_tube, map_add, show I • rc (v n) = ic (v n) from rfl, im_ic]
    exact (mem_tube.mp hx).add hv
  simp only [Price.fare_Z, Price.fare_m]
  apply up_disk (Price.norm_Z_le_mass _ _) hk
  rw [← h.deriv_line mem]
  simpa using p.initial (by simp : 0 < I.im) X

private theorem rise {z y} (hz : z ∈ L.tube) (hy : L.NN y) (X) :
    Fare.Rise (vertK d) ((P.price z).fare X) ((P.price (z + ic y)).fare X) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, (P.price (z + t • ic y)).mass X - (P.price z).mass X ≤
      vertK d * t * (P.price (z + ic y)).mass X := by
  obtain ⟨x,v,tx,tv,w⟩ := h.approx (L.tube_subset_ctube hz) hy
  obtain ⟨a,-,ha,ta⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let Q (n : ℕ) (t : ℝ) := P.price (x n + Complex.mk 0 t • rc (v n))
  have lim (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => (Q n (a n + t)).fare X)
      atTop (𝓝 ((P.price (z + t • ic y)).fare X)) := by
    have mem : z + t • ic y ∈ L.tube := by
      rw [mem_tube, map_add, map_smul, im_ic]
      exact (mem_tube.mp hz).add_nn (hy.smul ht)
    have eq (s : ℝ) (u : ι → ℝ) : Complex.mk 0 s • rc u = s • ic u := by
      rw [show Complex.mk 0 s = s • I by apply Complex.ext <;> simp, smul_assoc]; rfl
    simp only [Q, eq]
    apply h.fare_lim mem
    simpa using tx.add ((ta.add_const t).smul (continuous_ic.continuousAt.tendsto.comp tv))
  have l := lim 0 le_rfl
  have r := lim 1 zero_le_one
  simp only [add_zero, zero_smul] at l
  rw [one_smul] at r
  have bound {k : ℕ} (hk : k ≤ d) : (k:ℝ)*2 + k*2 ≤ vertK d := by
    have : (k:ℝ) ≤ d := by exact_mod_cast hk
    unfold vertK
    linarith
  have vertical (n) : ∃ k ≤ d, Price.Rise (Q n) ((k:ℝ)*2) := by
    obtain ⟨-, -, k, hk, v⟩ := w n
    exact ⟨k, hk, v.rise 0⟩
  constructor
  · apply Fare.rise_lim l r
    refine .of_forall fun n => ?_
    obtain ⟨k,hk,u⟩ := vertical n
    have le : a n ≤ a n + 1 := by simp
    refine ⟨u.mono (ha n) le X, fun p => ?_⟩
    refine (add_le_add (u.charge (ha n) le X) (u.test (ha n) le p X)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (bound hk) (Real.sqrt_nonneg _)
  intro t ht
  refine le_of_tendsto_of_tendsto' ((lim t ht.1).fare_m.sub l.fare_m)
    (r.fare_m.const_mul (vertK d * t)) (fun n => ?_)
  obtain ⟨k,hk,u⟩ := vertical n
  have b := u.speed (ha n) (le_add_of_nonneg_right ht.1) (by gcongr; exact ht.2)
    (u := a n + 1) X
  simp only [add_sub_cancel_left, one_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right u.K_nonneg).trans (bound hk)) ht.1)
      (Price.mass_nonneg _ _))

theorem bench : P.Bench d where
  regular := h.regular
  cont := h.cont
  degree := h.degree
  charge := h.charge
  initial hz _ hy := h.initial hz hy
  rise hz _ hy X := (h.rise hz hy X).1
  delta hz _ hy _ ht X := (h.rise hz hy X).2 _ ht

end Rays

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart
