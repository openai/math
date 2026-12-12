module

public import OAI.NumberTheory.Transcendence.Modularity.CM.Recursion
public import OAI.NumberTheory.Transcendence.Modularity.CM.Binary

/-!
# The CM seed

Assemble the theta function indexed by the active idèle rows. The
classicality criterion recognizes automorphy from finite slash orbits
and the good-prime recursion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Arith Arith.Local Filter

open PadicLogarithms.Gross.Quadratic.Theta UpperHalfPlane

variable {K : IntermediateField ℚ ℂ} [NumberField K]

namespace Imag

open NumberField

def absN (x : K) := |Algebra.norm ℚ x|

variable (k : Imag K)
include k

lemma absN_eq (x : K) :
    (absN x : ℝ) = (x : ℂ).re^2 + (x : ℂ).im^2 := by
  let v := InfinitePlace.mk K.val.toRingHom
  rw [absN, ← InfinitePlace.prod_eq_abs_norm, Finset.prod_eq_single_of_mem v
      (Finset.mem_univ _) (fun w _ h => (h (k.singleton.allEq w v)).elim), k.mult]
  change ‖(x : ℂ)‖^2 = _
  rw [Complex.sq_norm,sq,sq]
  rfl

lemma axis :
    ∃ t : K, 0 < absN t ∧
      ∀ x y : ℚ, absN (x • 1 + y • t) = x^2 + absN t * y^2 := by
  have := k.complex
  have h := IsTotallyComplex.complexEmbedding_not_isReal K.val.toRingHom
  rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, not_forall] at h
  obtain ⟨u,hu⟩ := h
  have hne : (u : ℂ).im ≠ 0 := mt Complex.conj_eq_iff_im.mpr hu
  let a := (absN (u+1) - absN (u-1)) / 4
  let t : K := u - a
  have ht : (t : ℂ).re = 0 := by
    simp [t]
    simp [a,k.absN_eq]
    ring
  have hi : (t : ℂ).im ≠ 0 := by simpa [t] using hne
  refine ⟨t, ?_, fun x y => ?_⟩
  · rw [← Rat.cast_pos (K := ℝ), k.absN_eq]
    positivity
  · apply Rat.cast_injective (α := ℝ)
    simp [k.absN_eq, Rat.smul_def, ht]
    ring

end Imag

namespace FormChar

open Imag

variable (θ : FormChar K) (k : Imag K)

def pulse (r : θ.Row) (z : ℍ) :=
  θ.term (θ.N r) r * e (θ.N r * (z:ℂ))

include k in
lemma rolls_region (t : Idele K) :
    Rolls (Binary.series (θ.region t) (fun x => θ.N (θ.row t) * absN x) K.val.toLinearMap) := by
  obtain ⟨w,hw,diag⟩ := k.axis
  apply Binary.of_basis k.rank _ _ _ (θ.region_periodic t) _ 1 w
    (θ.N_pos _) (mul_pos (θ.N_pos _) hw)
  · intro x y
    rw [diag]; ring
  · intro x hx
    rcases eq_or_ne x 0 with rfl|ne
    · exact ⟨0, by simp [absN]⟩
    let y := Units.mk0 x ne
    obtain ⟨n,e,-⟩ := θ.norm_rule _ ((θ.mem_region t y).mp hx).nonneg
    rw [map_mul, N_point] at e
    exact ⟨n,e.trans (Int.cast_natCast n).symm⟩

include k in
lemma rolls_coset (r : θ.Row) : Rolls (fun x => θ.pulse (r * θ.point x)) := by
  obtain ⟨t,rfl⟩ := θ.row_surjective r
  have h := (Rolls.comp_iff Units.val Units.val_injective ?_).mpr (θ.rolls_region k t)
  · apply (h.smul (θ.weight (θ.row t)).val).congr
    intro x z
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Binary.series,pulse,term]
    by_cases hx : x.val ∈ θ.region t
    · rw [ite_eq_left ⟨(θ.mem_region t x).mp hx,rfl⟩, Set.indicator_of_mem hx,
        map_mul,Units.val_mul,weight_point,map_mul θ.N,N_point,mul_assoc]
      rfl
    · rw [Set.indicator_of_notMem hx]
      simp [mt (θ.mem_region t x).mpr hx]
  · intro x hx z
    have : x = 0 := not_not.mp (fun h => hx ⟨Units.mk0 x h, rfl⟩)
    rw [this,Binary.series,Set.indicator]
    split <;> simp

include k in
lemma rolls : Rolls θ.pulse := by
  have := θ.finite_index
  apply Rolls.fibers (QuotientGroup.mk : θ.Row → θ.Row ⧸ θ.point.range) Set.finite_univ (by simp)
  intro i
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective i
  refine Rolls.fiber _ (fun _ _ h => θ.point_injective ((Equiv.mulLeft r).injective h)) ?_ (θ.rolls_coset k r)
  intro x
  rw [eq_comm (a := (QuotientGroup.mk x : θ.Row ⧸ θ.point.range))]
  rw [QuotientGroup.eq]
  exact exists_congr (fun _ => (Equiv.mulLeft r).eq_symm_apply.symm)

lemma period_slice (n : ℚ) (x : θ.Row) (z : ℍ) :
    θ.term n x * e (n * (z:ℂ)) = (θ.N ⁻¹' {n}).indicator (fun r => θ.pulse r z) x := by
  by_cases h : θ.N x = n
  · subst n
    simp [pulse]
  · simp [term,h]

include k in
lemma summable_term (n : ℚ) : Summable (θ.term n) := by
  obtain ⟨f,-,sf⟩ := θ.rolls k
  apply (((sf I).summable.indicator (θ.N ⁻¹' {n})).div_const (e (n * (I:ℂ)))).congr
  intro x
  rw [← θ.period_slice,mul_div_cancel_right₀]
  exact Complex.exp_ne_zero _

lemma a_outside (n : ℚ) (hn : n ∉ Set.range (Nat.cast : ℕ → ℚ)) :
    θ.a n = 0 := by
  have h (x) : θ.term n x = 0 := by
    by_contra ne
    obtain ⟨hx,rfl⟩ := θ.term_nonzero ne
    obtain ⟨m,hm,-⟩ := θ.norm_rule _ hx.nonneg
    exact hn ⟨m,hm.symm⟩
  simp [a,h]

open Function.Periodic in
lemma qseries (z : ℍ) (w : ℂ) (h : HasSum (fun r => θ.pulse r z) w) :
    HasSum (fun n : ℕ => θ.a n * qParam 1 z ^ n) w := by
  have h' : HasSum (fun n : ℚ => θ.a n * e (n * (z:ℂ))) w := by
    apply (h.tsum_fiberwise θ.N).congr_fun
    intro n
    rw [tsum_subtype _ (fun r => θ.pulse r z),a, ← tsum_mul_right]
    exact tsum_congr (fun r => θ.period_slice n r z)
  apply ((Nat.cast_injective (R := ℚ)).hasSum_iff _ |>.mpr h').congr_fun
  · intro n
    have hz : qParam 1 z = e z := by simp [qParam,e_apply]
    rw [Function.comp_apply,hz, ← e.map_nsmul_eq_pow, nsmul_eq_mul,Rat.cast_natCast]
  · intro n hn
    rw [θ.a_outside _ hn, zero_mul]

open Classicality in
lemma realizes [Recognize] {p : Nat.Primes} (C : GK K →* (OBar p)ˣ)
    (h : θ.Linked C) : Realized (traceFn k C) (neb k C) := by
  obtain ⟨f,hf,sf⟩ := θ.rolls k
  refine Recognize.sum ?_ (θ.recurs k C h (θ.summable_term k))
    (.of_forall (neb_ne_zero k C)) f (fun z => θ.qseries z _ (sf z))
    hf.zero_at hf.finite
  simpa only [Nat.cast_one] using θ.a_one k

end FormChar

theorem Seed.assemblyStep [CFT.Full] [Classicality.Recognize] : Seed where
  exists_lift hp _ _ k c hc h3 R := by
    obtain ⟨C,ha,θ,h⟩ := exists_formChar hp k c hc h3 R
    obtain ⟨f,hf⟩ := θ.realizes k C h
    refine ⟨C,ha,f,?_⟩
    filter_upwards [hf] with q hq
    refine ⟨hq.1.symm, ?_⟩
    rw [MixedTate.Modular.Weight.Newform.S, pow_zero, one_mul, hq.2]
    exact (FormChar.mul_neb k C q).symm

end OAI.NumberTheory.Transcendence.Modularity.CM
