module

public import OAI.NumberTheory.Langlands.Noise.LatticeBase
public import OAI.SetTheory.Langlands.Few

/-!
# Rounders

Approximate a complex target to bounded error in the base lattice,
uniformly bounded on inactive coordinates. Also choose bounded residuals
modulo each lattice with the cardinality control needed for denominator
corrections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open ArithmeticGeometry.Langlands

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

structure Rounder (S : Setup E K) (B : ℝ) where
  approx : ℂ → S.ring
  mem (z d) : approx z ∈ S.lat d
  act (z) : ‖S.act (approx z) - z‖ ≤ B
  off (z) : ‖S.off (approx z)‖ ≤ B
  rem : ℕ → S.ring → S.ring
  mem_rem (d x) : x - rem d x ∈ S.lat d
  congr {d x y} : x - y ∈ S.lat d → rem d x = rem d y
  act_rem (d x) : ‖S.act (rem d x)‖ ≤ B
  off_rem (d x) : ‖S.off (rem d x)‖ ≤ B

variable (S : Setup E K)
open InfinitePlace

private lemma rough (z : ℂ) :
    ∃ x, ‖S.σ x - z‖ ≤ 2 ∧ ∀ η ∈ S.others, ‖η x‖ ≤ 1 := by
  classical
  obtain ⟨i, hi⟩ := S.has_i
  let u : E := round z.re + round z.im * i
  have hu : ‖S.σ u - z‖ ≤ 1 := by
    rw [norm_sub_rev]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [u, hi] using
      (add_le_add (abs_sub_round z.re) (abs_sub_round z.im)).trans (by norm_num : _ ≤ (1 : ℝ))
  let g (v : InfinitePlace E) := if InfinitePlace.mk S.σ = v then u else 0
  obtain ⟨x, hx⟩ := (denseRange_algebraMap_pi E).exists_dist_lt
    (fun v ↦ algebraMap E (WithAbs v.1) (g v)) zero_lt_one
  rw [dist_comm, dist_eq_norm] at hx
  have h (η : E →+* ℂ) : ‖η x - η (g (InfinitePlace.mk η))‖ ≤ 1 := by
    rw [← map_sub]
    exact (norm_le_pi_norm _ (InfinitePlace.mk η)).trans hx.le
  refine ⟨x, (norm_sub_le_norm_sub_add_norm_sub _ (S.σ u) _).trans ?_, fun η hη ↦ ?_⟩
  · exact (add_le_add (by simpa [g] using h S.σ : ‖S.σ x - S.σ u‖ ≤ 1) hu).trans (by norm_num)
  · have hne : InfinitePlace.mk S.σ ≠ InfinitePlace.mk η :=
      mk_eq_iff.not.mpr (not_or.mpr ⟨Ne.symm hη.1, Ne.symm hη.2⟩)
    simpa [g, hne] using h η

lemma rounders : ∃ C, ∀ B, C ≤ B → Nonempty (Rounder S B) := by
  obtain ⟨w, hw, h⟩ := House.exists_smallSpan E
  let M : ℝ := finrank ℚ E * w
  refine ⟨M + 2, fun B hB => ?_⟩
  have hM : 0 ≤ M := by unfold M; positivity
  have hB' : M ≤ B := by linarith
  have int (x : E) : ∃ y : S.ring, (∀ d, y ∈ S.lat d) ∧
      ∀ η : E →+* ℂ, ‖η x - η y‖ ≤ M := by
    obtain ⟨y, hy, hy'⟩ := h.approx_integer x
    refine ⟨⟨y, Codec.norm_emb_le_one S.τ ⟨y, hy⟩⟩, fun d ↦ (isIntegral_natCast d).mul hy,
      fun η ↦ ?_⟩
    rw [← map_sub]
    exact (norm_embedding_le_house ..).trans hy'
  have ap (z : ℂ) : ∃ y : S.ring, (∀ d, y ∈ S.lat d) ∧
      ‖S.act y - z‖ ≤ B ∧ ‖S.off y‖ ≤ B := by
    obtain ⟨x, ha, ho⟩ := rough S z
    obtain ⟨y, hy, hy'⟩ := int x
    refine ⟨y, hy, (norm_sub_le_norm_sub_add_norm_sub _ (S.σ x) _).trans ?_,
      (S.off_le (hM.trans hB')).mpr fun η hη ↦ ?_⟩
    · rw [norm_sub_rev (S.act y)]
      exact (add_le_add (hy' S.σ) ha).trans hB
    · have := norm_sub_norm_le (η y) (η x)
      rw [norm_sub_rev] at this
      linarith [hy' η, ho η hη]
  choose approx mem act off using ap
  let p (d : ℕ) (x z : S.ring) :=
    x - z ∈ S.lat d ∧ ‖S.act z‖ ≤ B ∧ ‖S.off z‖ ≤ B
  let rem d x := Classical.epsilon (p d x)
  have spec d x : p d x (rem d x) := by
    apply Classical.epsilon_spec
    obtain ⟨y, hy, hy'⟩ := int x
    refine ⟨x - y, by simpa using hy d, by rw [map_sub]; exact (hy' S.σ).trans hB',
      (S.off_le (hM.trans hB')).mpr fun η _ ↦ ?_⟩
    change ‖η ((x : E) - ↑y)‖ ≤ _
    rw [map_sub]
    exact (hy' η).trans hB'
  refine ⟨⟨approx, mem, act, off, rem, fun d x ↦ (spec d x).1, ?_,
    fun d x ↦ (spec d x).2.1, fun d x ↦ (spec d x).2.2⟩⟩
  intro d x y hxy
  apply congrArg Classical.epsilon
  ext z
  unfold p
  refine and_congr_left' ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · rw [show y - z = x - z - (x - y) by abel]
    exact (S.lat d).sub_mem hx hxy
  · rw [← sub_add_sub_cancel x y z]
    exact (S.lat d).add_mem hxy hy

namespace Rounder

open SetTheory.Langlands

variable {S} {B : ℝ} (r : Rounder S B)

lemma rem_few {X : Type} [Finite X] {a d : ℕ} (ha : 0 < a) {f : X → S.ring}
    (h : ∀ x, f x ∈ S.lat (a * d)) :
    Few (a ^ finrank ℚ E) (fun x ↦ r.rem d (f x)) := by
  let g (x : X) : 𝓞 E := ⟨_, h x⟩
  let I := Ideal.span {(a : 𝓞 E)}
  have hcard : Nat.card (𝓞 E ⧸ I) = a ^ finrank ℚ E := by
    change Ideal.absNorm _ = _
    simp [I, Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank]
  have : Finite (𝓞 E ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hf : Few (a ^ finrank ℚ E) (fun x ↦ Ideal.Quotient.mk I (g x)) :=
    Few.iff_ncard.mpr ((Set.ncard_le_card _).trans hcard.le)
  apply hf.of_ker
  intro x y hxy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hxy)
  have h' : (d : E) * (↑(f x) - ↑(f y)) = ↑z := by
    apply mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a : E) ≠ 0)
    rw [← mul_assoc, ← Nat.cast_mul, mul_sub]
    simpa only [map_sub, map_mul, map_natCast] using!
      congrArg (algebraMap (𝓞 E) E) hz
  apply r.congr
  change IsIntegral ℤ ((d : E) * (↑(f x) - ↑(f y)))
  rw [h']; exact z.2

def node (w : ℝ) {m : ℕ} (i : Fin m × Fin m) : ℂ :=
  ⟨w * i.1.val, w * i.2.val⟩

private lemma fin_eq {w : ℝ} (hw : 0 < w) {m : ℕ} {i j : Fin m}
    (h : |w * i.val - w * j.val| < w) : i = j := by
  rw [← mul_sub, abs_mul, abs_of_pos hw, mul_lt_iff_lt_one_right hw, abs_lt] at h
  have h₁ : i.val < j.val + 1 := by exact_mod_cast (by linarith : (i.val : ℝ) < j.val + 1)
  have h₂ : j.val < i.val + 1 := by exact_mod_cast (by linarith : (j.val : ℝ) < i.val + 1)
  omega

private lemma node_inj {w : ℝ} (hw : 0 < w) {m : ℕ} {i j : Fin m × Fin m}
    (h : ‖node w i - node w j‖ < w) : i = j :=
  Prod.ext (fin_eq hw ((Complex.abs_re_le_norm _).trans_lt h))
    (fin_eq hw ((Complex.abs_im_le_norm _).trans_lt h))

def grid {m : ℕ} (i : Fin m × Fin m) : S.ring := r.approx (node (3 * B) i)

lemma grid_injective (hB : 0 < B) (m : ℕ) : Function.Injective (r.grid (m := m)) := by
  intro i j hij
  apply node_inj (by positivity : 0 < 3 * B)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.act (r.grid i)) _).trans_lt ?_
  rw [norm_sub_rev]
  apply lt_of_le_of_lt _ (by linarith : B + B < _)
  apply add_le_add (r.act _)
  rw [hij]; exact r.act _

lemma grid_mem {m : ℕ} (i : Fin m × Fin m) (d) : r.grid i ∈ S.lat d := r.mem _ _

lemma grid_act (hB : 0 < B) {m : ℕ} (i : Fin m × Fin m) :
    ‖S.act (r.grid i)‖ ≤ B + 6 * B * m := by
  apply (norm_le_norm_sub_add _ (node (3 * B) i)).trans
  apply add_le_add (r.act _)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |3 * B * i.1.val| + |3 * B * i.2.val| ≤ _
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h (j : Fin m) : (j.val : ℝ) < m := by exact_mod_cast j.isLt
  nlinarith [h i.1, h i.2]

lemma grid_off {m : ℕ} (i : Fin m × Fin m) : ‖S.off (r.grid i)‖ ≤ B := r.off _

end Rounder
end OAI.NumberTheory.Langlands.Noise
