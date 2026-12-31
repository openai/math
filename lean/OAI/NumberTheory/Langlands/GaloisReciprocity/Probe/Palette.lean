module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Target
public import OAI.NumberTheory.Langlands.CMSqrt

/-!
# Two-color CM palettes and marked trace detection

Each list consists of 4 blocks. First list: the object and 3 trivial blocks.
Second list: 4 copies of a reference. We can use identical unit vectors for
the two lists at the second color; hence normalization using a single CM
square root. If the reference traces are varying with a unitary CM phase,
we absorb that phase into the *first* color of the second list.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Set Filter
open scoped ComplexConjugate Topology

structure Ink where
  tint : Fin 4 → ℂ
  cm : ∀ i, tint i ∈ maximalCM ℂ
  unit : ∑ i, ‖tint i‖ ^ 2 = 1

structure Palette where
  x : Ink
  y : Ink
  late : Ink

namespace Palette
variable (p : Palette)

/-- Mixture with the trivial blocks. -/
def blend (v : ℂ) : ℂ :=
  ∑ i, conj (p.x.tint i) * p.late.tint i * (if i = 0 then v else 1)

def ref (b : ℂ) : ℂ :=
  ∑ i, conj (p.y.tint i) * p.late.tint i * b

def score (v b : ℂ) : ℝ :=
  (p.blend v * conj (p.ref b)).re

private def weight (f : Fin 4 → ℂ) : ℝ := Real.sqrt (∑ i, ‖f i‖ ^ 2)


open scoped ComplexOrder in
private lemma weight_cm {f : Fin 4 → ℂ} (hf : ∀ i, f i ∈ maximalCM ℂ) :
    (weight f : ℂ) ∈ maximalCM ℂ := by
  have eq : ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) = ∑ i, conj (f i) * f i := by
    simp [Complex.conj_mul']
  refine sqrt_mem_maximalCM ?_ ?_
  · rw [eq]
    suffices ∑ i, conj (f i) * f i ∈ maximalCM ℂ from this.1
    exact sum_mem fun i _ => mul_mem (map_mem_maximalCM _ (hf i)) (hf i)
  · intro σ
    rw [eq, map_sum]
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨_, a, ha⟩ := hf i
    rw [map_mul, ← (show a = conj (f i) from ha (RingHom.id ℂ)), ha σ]
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact_mod_cast sq_nonneg ‖σ (f i)‖

private def scale (f : Fin 4 → ℂ) (r : ℝ)
    (hf : ∀ i, f i ∈ maximalCM ℂ) (hr : weight f = r) (hr' : 0 < r) : Ink where
  tint i := f i / r
  cm i := div_mem (hf i) (hr ▸ weight_cm hf)
  unit := by
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.le, div_pow,
      ← Finset.sum_div]
    rw [div_eq_one_iff_eq (pow_ne_zero _ hr'.ne'), ← hr, weight, Real.sq_sqrt (by positivity)]


lemma exists_paint {w z : ℂ} (hw : w ∈ maximalCM ℂ) (hz : z ∈ maximalCM ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ maximalCM ℂ, ‖c‖ = 1 →
      ∃ p : Palette, (∀ v, p.blend v = (v+w) / r) ∧ (∀ b, p.ref (c*b) = (z*b) / r) := by
  let R : Fin 4 → ℂ := ![1, w, z, 0]
  have hR : ∀ i, R i ∈ maximalCM ℂ := by
    intro i; fin_cases i <;> simp [R, hw, hz]
  have hR' : 0 < weight R := by
    simp [weight, R, Fin.sum_univ_succ]
    positivity
  have h2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨Real.sqrt 2 * weight R, mul_pos h2 hR', fun c hc hc' => ?_⟩
  let X : Fin 4 → ℂ := ![1, 1, 0, 0]
  let Y : Fin 4 → ℂ := ![0, 0, c, c]
  have hX : ∀ i, X i ∈ maximalCM ℂ := by intro i; fin_cases i <;> simp [X]
  have hY : ∀ i, Y i ∈ maximalCM ℂ := by intro i; fin_cases i <;> simp [Y,hc]
  have hx : weight X = Real.sqrt 2 := by norm_num [X, weight, Fin.sum_univ_succ]
  have hy : weight Y = Real.sqrt 2 := by norm_num [Y, weight, Fin.sum_univ_succ, hc']
  refine ⟨⟨scale X _ hX hx h2, scale Y _ hY hy h2, scale R _ hR rfl hR'⟩, ?_, ?_⟩
  · intro v
    simp [blend, scale, X, R, Fin.sum_univ_succ]
    ring
  · intro b
    have h : conj c * c = 1 := by simp [Complex.conj_mul', hc']
    simp [ref, scale, Y, R, Fin.sum_univ_succ]
    conv_rhs => rw [← one_mul (_ / _)]; lhs; rw [← h]
    ring

private lemma I_cm : Complex.I ∈ maximalCM ℂ := by
  apply mem_maximalCM_of_norm_sq _ 1
  · intro σ
    rw [← norm_pow, ← map_pow, Complex.I_sq]; simp
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg

private lemma first_order {D b B : ℂ} (hB : B ≠ 0)
    (h : ∀ z ∈ maximalCM ℂ, 0 ≤ ((D + z*b)*conj (z*B)).re) :
    D = 0 := by
  have step z (hz : z ∈ maximalCM ℂ) : 0 ≤ (D * conj (z*B)).re := by
    let t (n : ℕ) : ℝ := 1 / (n+1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Continuous (fun u : ℝ => ((D + u*z*b) * conj (z*B)).re) := by fun_prop
    suffices 0 ≤ ((D + (0 : ℝ)*z*b) * conj (z*B)).re by simpa
    apply ge_of_tendsto' ((hc.tendsto _).comp ht)
    intro n
    have ht' : (t n : ℂ) ∈ maximalCM ℂ := by
      simp only [t, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one]
      exact div_mem (one_mem _) (add_mem (natCast_mem _ _) (one_mem _))
    have hn := h _ (mul_mem ht' hz)
    rw [mul_assoc (t n : ℂ) z B, map_mul, Complex.conj_ofReal,
      mul_left_comm, Complex.re_ofReal_mul] at hn
    exact nonneg_of_mul_nonneg_right hn (by unfold t; positivity)
  have both z (hz : z ∈ maximalCM ℂ) : (D * conj (z*B)).re = 0 := by
    refine le_antisymm ?_ (step _ hz)
    simpa only [neg_mul, map_neg, mul_neg, Complex.neg_re, neg_nonneg] using
      step (-z) (neg_mem hz)
  have he : D * conj B = 0 := by
    apply Complex.ext
    · simpa only [one_mul, Complex.zero_re] using both 1 (one_mem _)
    · have hi := both _ I_cm
      rw [map_mul, mul_left_comm, Complex.conj_I, neg_mul, Complex.neg_re,
        Complex.I_mul_re, neg_neg] at hi
      exact hi
  exact (mul_eq_zero.mp he).resolve_right ((map_ne_zero _).mpr hB)

private lemma glint_nonneg {s C T : ℝ} (hC : 0 < C)
    (h : ∀ ε, 0 < ε → -(C * glint ε * s) ≤ T * faint ε) : 0 ≤ s := by
  have h' ε (he : 0 < ε) : -(C*s) ≤ T*ε := by
    have hg : 0 < glint ε := by unfold glint; positivity
    rw [← mul_le_mul_iff_left₀ hg,
      show -(C*s) * glint ε = -(C * glint ε * s) by ring, mul_assoc T,
      show ε * glint ε = faint ε by unfold glint faint; ring]
    exact h ε he
  have le := ge_of_tendsto'
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T)
    (fun n => h' (1 / ((n : ℝ)+1)) (by positivity))
  rw [mul_zero, neg_nonpos] at le
  exact nonneg_of_mul_nonneg_right le hC

/-- Detection from inequalities of the indicated form with arbitrarily
small slack δ. The CM phase c can depend on δ. -/
lemma detect {v V b B : ℂ} {C T : ℝ}
    (hv : v ∈ maximalCM ℂ) (hb : b ∈ maximalCM ℂ)
    (hB : B ≠ 0) (hC : 0 < C)
    (h : ∀ δ : ℝ, 0 < δ →
      ∃ c ∈ maximalCM ℂ, ‖c‖ = 1 ∧
        ∀ p : Palette, p.blend v = p.ref (c*b) →
        ∀ ε : ℝ, 0 < ε →
          -(C * glint ε * p.score V (c*B)) ≤ δ + T * faint ε) :
    v = V := by
  symm
  apply sub_eq_zero.mp
  refine first_order (b := b) hB ?_
  intro z hz
  obtain ⟨r, hr, hpaint⟩ := exists_paint (sub_mem (mul_mem hz hb) hv) hz
  suffices 0 ≤ ((V - v + z*b)*conj (z*B)).re / (r*r) by
    rwa [le_div_iff₀ (mul_pos hr hr), zero_mul] at this
  refine glint_nonneg (T := T) hC fun ε he => ?_
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨c, hc, hc', htest⟩ := h δ hd
  obtain ⟨p, hp, hp'⟩ := hpaint c hc hc'
  have hi : p.blend v = p.ref (c*b) := by rw [hp, hp']; ring
  have L := htest p hi ε he
  rw [score, hp, hp', map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    show V + (z*b-v) = V-v+z*b by ring, ← Complex.ofReal_mul, Complex.div_ofReal_re] at L
  rwa [add_comm _ δ]

end Palette
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
