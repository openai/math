module

public import OAI.NumberTheory.Transcendence.Geo.SA.QE
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Measure facts for semialgebraic sets
-/

public section

namespace OAI.NumberTheory.Transcendence.Geo.SA

open MeasureTheory Set Filter Topology

variable {ι : Type*} [Fintype ι]

/-- A nonzero polynomial is nonzero almost everywhere.

Intersect a potential zero set with pencils of lines through a point
outside it. Fubini (with coordinates direction-vector, parameter) shows
there's a nonzero parameter at which almost every vector gives a nonzero
value. -/
theorem ae_eval_ne_zero {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    ∀ᵐ x ∂volume, MvPolynomial.eval x p ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [h, map_zero])
  have hae : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂volume, MvPolynomial.eval (a + t • x) p ≠ 0 := by
    rw [Measure.ae_ae_comm]
    · refine Eventually.of_forall fun x => ?_
      let q : Polynomial ℝ := MvPolynomial.aeval
        (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (x i)) p
      have hq (t : ℝ) : q.eval t = MvPolynomial.eval (a + t • x) p := by
        change Polynomial.aeval t q = MvPolynomial.aeval (a + t • x) p
        unfold q
        rw [MvPolynomial.comp_aeval_apply]
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rfl
      have hneq : q ≠ 0 := fun h => ha (by simpa [h] using (hq 0).symm)
      simp only [ae_iff, not_not, ← hq]
      exact (Polynomial.finite_setOfPred_isRoot hneq).measure_zero volume
    · exact (measurableSet_eq_fun ((p.continuous_eval.comp
        (continuous_const.add (continuous_fst.smul continuous_snd))).measurable)
        measurable_const).compl
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t, ht, haet⟩ := (hne.and hae).exists
  have hl := (volume.quasiMeasurePreserving_smul (inv_ne_zero ht)).comp
    (measurePreserving_add_left volume (-a)).quasiMeasurePreserving
  simpa only [Function.comp_apply, smul_inv_smul₀ ht, add_neg_cancel_left] using hl.ae haet

variable {R : Type*} [CommRing R] {e : R →+* ℝ}

theorem ae_eval₂_ne_zero (he : Function.Injective e) {p : MvPolynomial ι R} (hp : p ≠ 0) :
    ∀ᵐ x ∂volume, MvPolynomial.eval₂ e x p ≠ 0 := by
  simp only [← MvPolynomial.eval_map]
  exact ae_eval_ne_zero ((MvPolynomial.map_injective e he).ne hp |>.trans_eq (map_zero _))

theorem QF.measurableSet {p : (ι → ℝ) → Prop} (hp : QF e p) :
    MeasurableSet {x | p x} := by
  induction hp with
  | pos f =>
    simp only [← MvPolynomial.eval_map]
    exact measurableSet_lt measurable_const (MvPolynomial.continuous_eval _).measurable
  | and _ _ hp hq => exact hp.inter hq
  | not _ h => exact h.compl

omit [Fintype ι] in
/-- Quantifier-free predicates are locally constant away from a single
hypersurface. -/
theorem QF.off_hypersurface [IsDomain R]
    {p : (ι → ℝ) → Prop} (hp : QF e p) :
    ∃ f : MvPolynomial ι R, f ≠ 0 ∧
      ∀ x, MvPolynomial.eval₂ e x f ≠ 0 → ∀ᶠ y in 𝓝 x, (p y ↔ p x) := by
  induction hp with
  | pos f =>
    by_cases h : f = 0
    · subst f
      exact ⟨1, one_ne_zero, fun _ _ => by simp⟩
    refine ⟨f, h, fun x hx => ?_⟩
    have hc : Continuous (fun y => MvPolynomial.eval₂ e y f) := by
      simp only [← MvPolynomial.eval_map]
      exact MvPolynomial.continuous_eval _
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact (hc.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun _ h => iff_of_false (not_lt.mpr h.le) hx.not_gt
    · exact (hc.continuousAt.eventually (lt_mem_nhds hx)).mono
        fun _ h => iff_of_true h hx
  | and _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, hf'⟩ := ih₁
    obtain ⟨g, hg, hg'⟩ := ih₂
    refine ⟨f * g, mul_ne_zero hf hg, fun x hx => ?_⟩
    rw [MvPolynomial.eval₂_mul, mul_ne_zero_iff] at hx
    exact ((hf' x hx.1).and (hg' x hx.2)).mono fun _ h => and_congr h.1 h.2
  | not _ ih =>
    obtain ⟨f, hf, hf'⟩ := ih
    exact ⟨f, hf, fun x hx => (hf' x hx).mono fun _ h => not_congr h⟩

omit [Fintype ι] in
theorem QF.vanishes_of_interior_empty [IsDomain R] {s : Set (ι → ℝ)}
    (hs : QF e (fun x => x ∈ s)) (h : interior s = ∅) :
    ∃ f : MvPolynomial ι R, f ≠ 0 ∧ ∀ x ∈ s, MvPolynomial.eval₂ e x f = 0 := by
  obtain ⟨f, hf, hf'⟩ := hs.off_hypersurface
  refine ⟨f, hf, fun x hxs => ?_⟩
  by_contra hx
  have hx' : x ∈ interior s :=
    mem_interior_iff_mem_nhds.mpr ((hf' x hx).mono fun _ h => h.mpr hxs)
  rw [h] at hx'
  exact hx'

theorem QF.volume_zero_of_interior_empty [IsDomain R] {s : Set (ι → ℝ)}
    (hs : QF e (fun x => x ∈ s)) (he : Function.Injective e) (h : interior s = ∅) :
    volume s = 0 := by
  obtain ⟨f, hf, hf'⟩ := hs.vanishes_of_interior_empty h
  have hae : ∀ᵐ x ∂volume, x ∉ s :=
    (ae_eval₂_ne_zero he hf).mono fun x hx hxs => hx (hf' x hxs)
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hae

theorem eval₂_finSuccEquiv {n : ℕ} (p : MvPolynomial (Fin (n+1)) R)
    (y : ℝ) (x : Fin n → ℝ) :
    (MvPolynomial.finSuccEquiv R n p).eval₂ (MvPolynomial.eval₂Hom e x) y =
      MvPolynomial.eval₂ e (Fin.cons y x) p := by
  change (((Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom e x) y).comp
    (MvPolynomial.finSuccEquiv R n).toAlgHom.toRingHom) p) =
    MvPolynomial.eval₂Hom e (Fin.cons y x) p
  congr 1
  ext a
  · simp [MvPolynomial.finSuccEquiv_apply]
  · cases a using Fin.cases <;>
      simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]

/-- A function with semialgebraic graph satisfies a polynomial equation
over the rationals (over the coefficient ring in general). -/
theorem QF.has_polynomial_law [IsDomain R] {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (h : QF e (fun z : Fin (n+1) → ℝ => f (Fin.tail z) = z 0)) :
    ∃ p : Polynomial (MvPolynomial (Fin n) R), p ≠ 0 ∧
      ∀ x, p.eval₂ (MvPolynomial.eval₂Hom e x) (f x) = 0 := by
  let s := {z : Fin (n+1) → ℝ | f (Fin.tail z) = z 0}
  have he : interior s = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have hz' : f (Fin.tail z) = z 0 := show z ∈ s from interior_subset hz
    have ht : Tendsto (fun u => Fin.cons (α := fun _ => ℝ) u (Fin.tail z))
        (𝓝 (z 0)) (𝓝 z) := by
      nth_rw 3 [← Fin.cons_self_tail z]
      exact (by fun_prop : Continuous _).continuousAt
    have : ∀ᶠ u in 𝓝 (z 0), Fin.cons u (Fin.tail z) ∈ s :=
      ht.eventually (mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨u, hu, hu'⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (z 0)))).exists
    simp [s, hz'] at hu
    exact (ne_of_lt hu') hu
  obtain ⟨p, hp, hps⟩ := h.vanishes_of_interior_empty (s := s) he
  refine ⟨_, ((MvPolynomial.finSuccEquiv R n).injective.ne hp).trans_eq (map_zero _), fun x => ?_⟩
  rw [eval₂_finSuccEquiv]
  exact hps _ (by simp [s])

end OAI.NumberTheory.Transcendence.Geo.SA
