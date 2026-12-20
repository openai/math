module

public import OAI.NumberTheory.ShaFiniteness.Pad.Radius
import OAI.NumberTheory.RankCircuits.Place.Uniformizer
import Mathlib.LinearAlgebra.Lagrange

/-!
# Expansion in a local uniformizer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {e : Pad p}

open Polynomial


lemma cp_sum_dominant {ι : Type*} {s : Finset ι} {f : ι → Cp p}
    {i : ι} (hi : i ∈ s) (pos : 0 < ‖f i‖)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  apply cp_norm_eq_of_sub_lt
  rw [← Finset.sum_erase_eq_sub hi]
  rcases (s.erase i).eq_empty_or_nonempty with h0|hne
  · simpa [h0] using pos
  obtain ⟨j,hj,hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  exact hj'.trans_lt (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))

/-- If the powers have values distinct modulo the value group of N,
the evaluation norm is at least the norm of every term. -/
lemma term_le (N : Amb) {x : ℂ} (pos : 0 < ‖e x‖) (lt : ‖e x‖ < 1) {d : ℕ}
    (gap : ∀ y ∈ N, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖ ^ d)
    {P : ℂ[X]} (hP : ∀ i, P.coeff i ∈ N) (hd : P.natDegree < d)
    {i : ℕ} (hi : i < d) :
    ‖e (P.coeff i)‖ * ‖e x‖ ^ i ≤ ‖e (P.eval x)‖ := by
  let f j := e (P.coeff j * x ^ j)
  have eh j : ‖f j‖ = ‖e (P.coeff j)‖ * ‖e x‖ ^ j := by simp [f, norm_mul]
  have ne {j k : ℕ} (l : j < k) (hk : k < d) (pk : 0 < ‖f k‖) :
      ‖f j‖ ≠ ‖f k‖ := by
    intro eq
    have rat : ‖e (P.coeff j / P.coeff k)‖ = ‖e x‖ ^ (k - j) := by
      rw [eh] at pk
      rw [map_div₀, norm_div, div_eq_iff (left_ne_zero_of_mul pk.ne')]
      apply mul_right_cancel₀ (pow_pos pos j).ne'
      rw [← eh, eq, eh, mul_comm (_ ^ (k-j)), mul_assoc, ← pow_add, Nat.sub_add_cancel l.le]
    have h := gap _ (N.div_mem (hP j) (hP k))
      (rat.trans_lt (pow_lt_one₀ pos.le lt (by omega)))
    exact (pow_right_strictAnti₀ pos lt (by omega)).not_ge (rat.symm.trans_le h)
  rw [← eh, eval_eq_sum_range' hd, map_sum]
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range d) (fun j => ‖f j‖)
    ⟨i, Finset.mem_range.mpr hi⟩
  refine (h i (Finset.mem_range.mpr hi)).trans ?_
  by_cases pk : 0 < ‖f k‖
  · refine (cp_sum_dominant hk pk fun j hj hn => (h j hj).lt_of_ne ?_).ge
    rcases hn.lt_or_gt with l|l
    · exact ne l (Finset.mem_range.mp hk) pk
    · exact fun e => ne l (Finset.mem_range.mp hj) (pk.trans_eq e.symm) e.symm
  exact (not_lt.mp pk).trans (norm_nonneg _)


variable {K : Amb} [NumberField K] {x : ℂ}

/-- Integral interpolation across the absolute inertia orbit. -/
lemma Uniform.expand (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ a : Orbit K e, P.eval (rep a x) = rep a y := by
  classical
  let s : Finset (Orbit K e) := Finset.univ
  let r (a : Orbit K e) := rep a y
  let P := Lagrange.interpolate s (fun a => rep a x) r
  have he (a : Orbit K e) : P.eval (rep a x) = rep a y :=
    Lagrange.eval_interpolate_at_node _ hx.inj.injOn (Finset.mem_univ a)
  have h0 := he 1
  rw [rep_one hx.mem, rep_one hy] at h0
  have hd : P.degree < s.card := Lagrange.degree_interpolate_lt _ hx.inj.injOn
  have hP i : P.coeff i ∈ ur e := by
    rw [mem_iff_fixed]
    intro g hg
    have h : P.map g.toRingHom = P := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hx.inj.injOn
        (degree_map_le.trans_lt hd) hd (fun a _ => ?_)
      let u : inertia e := ⟨g,hg⟩
      rw [he, ← smul_inv_smul u a, rep_smul _ _ hx.mem, rep_smul _ _ hy]
      change (P.map g.toRingHom).eval (g.toRingHom _) = _
      rw [eval_map_apply, he]
      rfl
    exact (coeff_map g.toRingHom i).symm.trans (congrArg (fun Q => Q.coeff i) h)

  have hdn : P.natDegree < idx K e := by
    by_cases hz : P = 0
    · simpa [hz] using (idx_pos (K := K) (e := e))
    rw [natDegree_lt_iff_degree_lt hz]
    simpa only [s, Finset.card_univ, card_orbit] using hd
  refine ⟨P, fun i => ?_, he⟩
  rcases lt_or_ge i (idx K e) with hil|hig
  · have pos := rad_pos.trans_eq hx.norm.symm
    have lt := hx.norm.trans_lt rad_lt
    have hb := term_le _ pos lt
      (fun _ hm hlt => (ur_bound hm hlt).trans_eq (by rw [hx.norm, rad_pow])) hP hdn hil
    rw [h0, hx.norm] at hb
    by_contra! hn
    have hi' : ‖e (P.coeff i)‖⁻¹ ≤ (p.val : ℝ)⁻¹ := by
      have hv : ‖e (P.coeff i)⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hn
      simpa using ur_bound ((ur e).inv_mem (hP i)) hv
    have hr := pow_right_strictAnti₀ (rad_pos (K := K) (e := e)) rad_lt hil
    refine (hi'.trans_lt (rad_pow.symm.trans_lt hr)).not_ge ?_
    rw [← one_div, le_div_iff₀' (zero_lt_one.trans hn)]
    exact hb.trans hi
  · simp [coeff_eq_zero_of_natDegree_lt (hdn.trans_le hig)]


lemma cp_le {a b : cpInt p} (h : a ∣ b) : ‖(b : Cp p)‖ ≤ ‖(a : Cp p)‖ := by
  obtain ⟨z,rfl⟩ := h
  change ‖(a : Cp p) * z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.property

def Uniform.node (hx : Uniform K e x) (a : Orbit K e) : cpInt p :=
  ⟨e (rep a x), (rep_norm a hx.mem).trans_le (hx.norm.trans_le rad_lt.le)⟩

lemma Uniform.node_injective (hx : Uniform K e x) : Function.Injective hx.node :=
  fun _ _ h => hx.inj (e.injective (congrArg Subtype.val h))

lemma Uniform.expand_cp (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : Polynomial (cpInt p),
      ∀ a, (↑(P.eval (hx.node a) : cpInt p) : Cp p) = e (rep a y) := by
  obtain ⟨P,hP,h⟩ := hx.expand hy hi
  let i := algebraMap (cpInt p) (Cp p)
  have hl : P.map e.toRingHom ∈ lifts i := (lifts_iff_coeff_lifts ..).mpr (fun j => by
    rw [coeff_map]; exact ⟨⟨_, hP j⟩, rfl⟩)
  obtain ⟨Q,hQ⟩ := (mem_lifts ..).mp hl
  refine ⟨Q,fun a => ?_⟩
  change i _ = _
  rw [← eval_map_apply, hQ]
  change (P.map _).eval (e.toRingHom _) = _
  rw [eval_map_apply, h]
  rfl


lemma Uniform.distance_le (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) (a b : Orbit K e) :
    ‖e (rep a y) - e (rep b y)‖ ≤ ‖e (rep a x) - e (rep b x)‖ := by
  obtain ⟨P,hP⟩ := hx.expand_cp hy hi
  rw [← hP, ← hP]
  exact cp_le (sub_dvd_eval_sub (hx.node a) (hx.node b) P)

end OAI.NumberTheory.ShaFiniteness.Ram
