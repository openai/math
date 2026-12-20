module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Affine
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Hecke traces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


lemma primitive_root {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp _ hn

lemma root_two : root 2 = -1 := by
  unfold root
  rw [show 2*π*I/(↑(2:ℕ)) = π*I by push_cast; ring, exp_pi_mul_I]

lemma roots_sum {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range n, (root n ^ j)^k = if n ∣ k then (n:ℂ) else 0 := by
  simp_rw [pow_right_comm (root n) _ k]
  have h := primitive_root hn
  split
  · rename_i d
    rw [(h.pow_eq_one_iff_dvd k).mpr d]
    simp
  · rename_i d
    rw [geom_sum_eq (mt (h.pow_eq_one_iff_dvd k).mp d), pow_right_comm, h.pow_eq_one]
    simp

lemma trace_coeff {n : ℕ} (hn : n ≠ 0) (f : PowerSeries ℂ) (k : ℕ) :
    coeff k (∑ j ∈ Finset.range n, (Aff.twist n hn j).sub f) =
      (if n ∣ k then (n:ℂ) else 0) * coeff k f := by
  simp_rw [map_sum, Aff.sub_twist, coeff_rescale, ← Finset.sum_mul, roots_sum hn]

namespace RoughHecke

variable {B : ℕ} {a : ℕ → ℤ}

lemma series_ne (h : RoughHecke B a) : PowerSeries.mk a ≠ 0 := by
  intro e
  have := congrArg (coeff 1) e
  simp [h.one] at this

lemma series_odd (h : RoughHecke B a) :
    (Aff.twist 2 (by decide) 1).sub (intSeries a) = -intSeries a := by
  ext n
  rw [Aff.sub_twist,root_two,pow_one,coeff_rescale,map_neg,coeff_intSeries]
  rcases Nat.even_or_odd n with e|o
  · have := h.support n ⟨2,Nat.prime_two⟩ e.two_dvd h.two_le
    simp [this]
  · rw [o.neg_one_pow,neg_one_mul]

lemma trace (h : RoughHecke B a) {l : ℕ} (hl : l.Prime) (hb : B < l) :
    a l • (l • (Aff.dil l hl.ne_zero).sub (intSeries a)) =
      l^2 • (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)).sub (intSeries a) +
      ∑ j ∈ Finset.range l, (Aff.twist l hl.ne_zero j).sub (intSeries a) := by
  ext n
  rw [map_zsmul,map_nsmul,map_add,map_nsmul,trace_coeff,
    Aff.sub_dil,Aff.sub_dil,nsmul_eq_mul,nsmul_eq_mul,zsmul_eq_mul]
  by_cases d : l ∣ n
  · obtain ⟨m,rfl⟩ := d
    have r := h.hecke ⟨l,hl⟩ hb m
    change a (l*m) = _ at r
    rw [coeff_expand_mul,coeff_expand,coeff_intSeries,ite_eq_left (dvd_mul_right ..),
      coeff_intSeries,coeff_intSeries,r,sq,
      Nat.mul_div_mul_left _ _ hl.pos]
    by_cases dm : l ∣ m <;> simp [mul_dvd_mul_iff_left hl.ne_zero, dm] <;> ring
  · rw [coeff_expand,coeff_expand,ite_eq_right d,ite_eq_right d,
      ite_eq_right (fun e => d (dvd_trans (dvd_pow_self _ (by decide)) e))]
    ring

end RoughHecke

lemma Shows.nsmul {h : ℝ} {f : ℍ → ℂ} {s} (hf : Shows h s f) (n : ℕ) :
    Shows h (n • s) (n • f) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hf.smul (n:ℂ)

lemma Shows.zsmul {h : ℝ} {f : ℍ → ℂ} {s} (hf : Shows h s f) (n : ℤ) :
    Shows h (n • s) (n • f) := by
  simpa only [Int.cast_smul_eq_zsmul] using hf.smul (n:ℂ)

lemma Shows.sum {h : ℝ} {α : Type} (t : Finset α)
    (s : α → PowerSeries ℂ) (f : α → ℍ → ℂ)
    (hf : ∀ i ∈ t, Shows h (s i) (f i)) : Shows h (∑ i ∈ t, s i) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero h
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun _ h => hf _ (Finset.mem_insert_of_mem h))

lemma RoughHecke.trace_fn {B : ℕ} {a : ℕ → ℤ} (h : RoughHecke B a)
    {f : ℍ → ℂ} (hf : Shows 1 (intSeries a) f)
    {l : ℕ} (hl : l.Prime) (hb : B < l) :
    a l • (l • (f ∘ (Aff.dil l hl.ne_zero).move)) =
      l^2 • (f ∘ (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)).move) +
      ∑ j ∈ Finset.range l, (f ∘ (Aff.twist l hl.ne_zero j).move) := by
  refine (((Aff.shows _ hf).nsmul l).zsmul (a l)).unique ?_
  rw [h.trace hl hb]
  exact ((Aff.shows _ hf).nsmul _).add (.sum _ _ _ fun _ _ => Aff.shows _ hf)

end OAI.NumberTheory.RankCircuits.XL.Quasi
