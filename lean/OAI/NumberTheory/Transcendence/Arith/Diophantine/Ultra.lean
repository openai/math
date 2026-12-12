module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
public import OAI.NumberTheory.Transcendence.Shared.HeightScale
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Bounds
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# Ultrafilter test polynomials

If an integer polynomial approximation bound as in P1 eq:intro-height fails,
one can choose a scale tending to infinity such that a polynomial with light
coefficients has a tiny but nonvanishing evaluation.

We use polynomials with coefficients in a subring of the sequence ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ExpScale

variable {ι : Type*} (s : ExpScale ι)

/-- Light sequences with values in a fixed field (of algebraic numbers). -/
def lightRing (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F] :
    Subring (ι → ℂ) where
  carrier := {x | s.OfLight F x}
  add_mem' := OfLight.add
  mul_mem' := OfLight.mul
  neg_mem' := OfLight.neg
  zero_mem' := s.ofLight_const (zero_mem F)
  one_mem' := s.ofLight_const (one_mem F)

variable (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F]

lemma mem_lightRing {x : ι → ℂ} : x ∈ s.lightRing F ↔ s.OfLight F x := Iff.rfl

/-- Specialize the sequence. -/
def lightSpec (i : ι) : s.lightRing F →+* ℂ :=
  (Pi.evalRingHom _ i).comp (s.lightRing F).subtype

lemma lightSpec_light (x : s.lightRing F) : s.OfLight F (fun i ↦ s.lightSpec F i x) := x.2

end OAI.NumberTheory.Transcendence.ExpScale

namespace MvPolynomial

/-- Lift a family of polynomials through a family of ring homomorphisms. -/
lemma exists_map_family {ι σ R S : Type*} [Finite σ] [CommSemiring R] [CommSemiring S]
    (f : ι → R →+* S) (p : ι → MvPolynomial σ S)
    (d : ℕ) (hd : ∀ i, (p i).totalDegree ≤ d)
    (hc : ∀ e, ∃ c : R, ∀ i, f i c = coeff e (p i)) :
    ∃ q : MvPolynomial σ R, q.totalDegree ≤ d ∧ ∀ i, map (f i) q = p i := by
  classical
  choose c hc using hc
  let t : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le d).toFinset
  refine ⟨∑ e ∈ t, monomial e (c e), ?_, ?_⟩
  · refine totalDegree_le_iff.mpr fun a ha ↦ ?_
    obtain ⟨e, he, hae⟩ := mem_support_sum ha
    rw [eq_of_mem_support_monomial hae]
    exact (Finsupp.finite_of_degree_le d).mem_toFinset.mp he
  · intro i
    simp only [map_sum, map_monomial, hc]
    exact (as_sum_of_support_subset (p := p i) (s := t) fun e he ↦
      (Finsupp.finite_of_degree_le d).mem_toFinset.mpr (totalDegree_le_iff.mp (hd i) e he)).symm

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real Filter

variable {σ : Type*} {x : σ → ℂ}

/-- Failure produces a sequence of nonzero evaluations with arbitrarily rapid
decay relative to some scale tending to infinity. No need to prune bounded
heights first; one can enlarge the scale. -/
lemma failure_sequence (hx : ¬ HasFiniteIntMeasure x) :
    ∃ (d : ℕ) (h : ℕ → ℕ) (p : ℕ → MvPolynomial σ ℤ), ∀ n,
      n < h n ∧ (p n).totalDegree ≤ d ∧
      (∀ i, ‖coeff i (p n)‖ ≤ Real.exp (h n)) ∧ aeval x (p n) ≠ 0 ∧
      ‖aeval x (p n)‖ ≤ Real.exp (-(n : ℝ) * h n) := by
  unfold HasFiniteIntMeasure at hx
  push Not at hx
  obtain ⟨d, hd⟩ := hx
  refine ⟨d, ?_⟩
  suffices ∀ n : ℕ, ∃ (h : ℕ) (p : MvPolynomial σ ℤ),
      n < h ∧ p.totalDegree ≤ d ∧
      (∀ i, ‖coeff i p‖ ≤ Real.exp h) ∧ aeval x p ≠ 0 ∧
      ‖aeval x p‖ ≤ Real.exp (-(n : ℝ) * h) by
    choose h p hp using this
    exact ⟨h, p, hp⟩
  intro n
  let a : ℝ := 1 + ((n : ℝ) + 2) / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨H,hH,p,hpd,hpc,hpn,hlt⟩ := hd (((n : ℝ) + 1) * a) (by positivity)
  change (2 : ℝ) ≤ H at hH
  have ht : 0 < H := (by norm_num : (0 : ℝ) < 2).trans_le hH
  have hl' : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH

  let h := ⌈Real.log H + n + 1⌉₊
  have low : Real.log H + n + 1 ≤ h := Nat.le_ceil _
  have high : (h : ℝ) ≤ a * Real.log H := calc
    _ ≤ Real.log H + n + 1 + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    _ = Real.log H + ((n : ℝ)+2) / Real.log 2 * Real.log 2 := by
      rw [div_mul_cancel₀ _ hl.ne']
      ring
    _ ≤ _ := by
      unfold a
      rw [add_mul, one_mul]
      gcongr
  refine ⟨h, p, Nat.cast_lt (α := ℝ) |>.mp (by linarith), hpd, ?_, hpn, hlt.le.trans ?_⟩
  · intro i
    exact (hpc i).trans ((Real.log_le_iff_le_exp ht).mp (by linarith))
  · rw [Real.rpow_def_of_pos ht, Real.exp_le_exp, mul_neg, neg_mul,
      neg_le_neg_iff, mul_comm (Real.log H), mul_assoc]
    exact mul_le_mul (by linarith) high (by positivity) (by positivity)

lemma td_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset ..)

/-- A light test polynomial witnessing failure. -/
def TinyTest (x : σ → ℂ) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F]
    (s : ExpScale ℕ) : Prop :=
  ∃ q : MvPolynomial σ (s.lightRing F),
    (s.Tiny fun n ↦ eval₂ (s.lightSpec F n) x q) ∧
      ∀ n, eval₂ (s.lightSpec F n) x q ≠ 0

variable [Finite σ] (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ F]

lemma exists_tinyTest_sequence (hx : ¬ HasFiniteIntMeasure x) :
    ∃ h : ℕ → ℕ, (∀ n, 0 < h n) ∧ Tendsto h atTop atTop ∧
      ∀ s : ExpScale ℕ, (s.U : Filter ℕ) ≤ atTop → (∀ n, s.B n = h n) →
        TinyTest x F s := by
  obtain ⟨d, h, p, hp⟩ := failure_sequence hx
  refine ⟨h, fun n ↦ Nat.zero_le n |>.trans_lt (hp n).1,
    tendsto_atTop_mono (fun n ↦ (hp n).1.le) tendsto_id, fun s hs he ↦ ?_⟩
  let p' (n : ℕ) := map (algebraMap ℤ ℂ) (p n)
  have hcoeff e : (fun n ↦ coeff e (p' n)) ∈ s.lightRing F := by
    simp only [p', coeff_map]

    refine ⟨fun _ ↦ F.intCast_mem _, s.heightO_iff.mpr ⟨1, zero_lt_one, .of_forall fun n ↦ ?_⟩⟩
    change height ((coeff e (p n) : ℤ) : ℂ) ≤ _
    rw [height_intCast, Real.log_le_iff_le_exp (by positivity), one_mul, he]
    exact max_le (Real.one_le_exp (by positivity)) ((hp n).2.2.1 e)
  obtain ⟨q, _, hq⟩ := exists_map_family (s.lightSpec F) p' d
    (fun n ↦ (td_map_le _ _).trans (hp n).2.1)
    (fun e ↦ ⟨⟨_, hcoeff e⟩, fun _ ↦ rfl⟩)
  have eq (n) : eval₂ (s.lightSpec F n) x q = aeval x (p n) := by
    rw [← eval_map, hq, aeval_def, ← eval_map]
  refine ⟨q, s.tiny_iff.mpr (fun c ↦ ?_), fun n ↦ eq n ▸ (hp n).2.2.2.1⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.mono_left hs).eventually
    (eventually_ge_atTop c)] with n hn
  rw [eq, he]
  exact (hp n).2.2.2.2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hn) (by positivity)))

lemma exists_tinyTest (hx : ¬ HasFiniteIntMeasure x) : ∃ s, TinyTest x F s := by
  obtain ⟨h, _, ht, hh⟩ := exists_tinyTest_sequence F hx
  exact ⟨⟨_, _, tendsto_natCast_atTop_atTop.comp (ht.mono_left (Ultrafilter.of_le _))⟩,
    hh _ (Ultrafilter.of_le _) (fun _ ↦ rfl)⟩

end OAI.NumberTheory.Transcendence.Arith
