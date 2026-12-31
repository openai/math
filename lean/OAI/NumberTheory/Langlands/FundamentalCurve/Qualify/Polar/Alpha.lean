module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar.Prefix
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Slope of prefix curve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar

open ArithmeticIntersections Arith Set Filter Topology
open scoped Ac
variable {R : Arith} {v : Place R} {A : R.Bundle} {d : ℝ}

def alpha (e : v.Eval) (E : Win v d A) (s : ℝ) : ℝ :=
  if s < d then -derivWithin (length e E) (Ici s) s else A.rank

variable [SlopeKit R] (e : v.Eval)

theorem Presented.deriv {E : Win v d A} {Q} {f : Mor A.obj Q}
    (h : Presented E f) {s} (hs : s ∈ Ico 0 d) :
    HasDerivWithinAt (length e E) (e.slope Q s - A.rank) (Ici s) s := by
  have da : HasDerivWithinAt (fun t => A.rank * t) A.rank (Ici s) s := by
    simpa using (hasDerivWithinAt_id s (Ici s)).const_mul A.rank
  apply (((e.hasDeriv_trace Q hs.1).Ici_of_Ioi.sub da).add_const
    (e.len E.obj)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [Icc_mem_nhdsGE hs.2] with t ht
  exact h.length_eq e ⟨hs.1.trans ht.1, ht.2⟩

theorem Presented.alpha_eq {E : Win v d A} {Q} {f : Mor A.obj Q}
    (h : Presented E f) {s} (hs : s ∈ Ico 0 d) :
    alpha e E s = A.rank - e.slope Q s := by
  rw [alpha, ite_eq_left hs.2, (h.deriv e hs).derivWithin (uniqueDiffWithinAt_Ici _), neg_sub]

variable (E : Win v d A)

theorem continuousOn_length : ContinuousOn (length e E) (Icc 0 d) := by
  obtain ⟨U, h⟩ := exists_presented E
  exact (((e.continuous_trace_time U.quot).sub
    (continuous_const.mul continuous_id')).add continuous_const).continuousOn.congr
      fun _ hs => h.length_eq e hs

theorem hasDeriv_length {s} (hs : s ∈ Ico 0 d) :
    HasDerivWithinAt (length e E) (-alpha e E s) (Ici s) s := by
  obtain ⟨U, h⟩ := exists_presented E
  rw [h.alpha_eq e hs, neg_sub]
  exact h.deriv e hs

theorem alpha_mem {s} (hs : s ∈ Icc 0 d) : alpha e E s ∈ Icc 0 A.rank := by
  by_cases lt : s < d
  · obtain ⟨U, h⟩ := exists_presented E
    rw [h.alpha_eq e ⟨hs.1, lt⟩]
    have := e.slope_le_of_epic h.1 s
    exact ⟨sub_nonneg.mpr (this.trans_eq (e.slope_bundle A s)),
      sub_le_self _ (e.slope_nonneg ..)⟩
  rw [alpha, ite_eq_right lt]
  exact ⟨(e.slope_nonneg A.obj s).trans_eq (e.slope_bundle A s), le_rfl⟩

theorem alpha_mono : MonotoneOn (alpha e E) (Icc 0 d) := by
  intro s hs t ht le
  by_cases lt : t < d
  · obtain ⟨U, h⟩ := exists_presented E
    rw [h.alpha_eq e ⟨hs.1, le.trans_lt lt⟩, h.alpha_eq e ⟨ht.1, lt⟩]
    exact sub_le_sub_left (e.slope_anti _ le) _
  simpa only [show alpha e E t = A.rank by rw [alpha, ite_eq_right lt]]
    using (alpha_mem e E hs).2

theorem alpha_max {s t} (hs : s ∈ Icc 0 d) (ht : t ∈ Icc 0 d) :
    length e E t + alpha e E s * t ≤ length e E s + alpha e E s * s := by
  let f (x) := length e E x + alpha e E s * x
  let g (_ : ℝ) := f s
  have fc : ContinuousOn f (Icc 0 d) :=
    (continuousOn_length e E).add (continuousOn_const.mul continuousOn_id)
  have df (x) (hx : x ∈ Ico 0 d) :
      HasDerivWithinAt f (-alpha e E x + alpha e E s) (Ici x) x :=
    (hasDeriv_length e E hx).add (by simpa using
      (hasDerivWithinAt_id x (Ici x)).const_mul (alpha e E s))
  have np {x y : ℝ} (h : y ≤ x) : -x + y ≤ 0 := by linarith only [h]
  have nn {x y : ℝ} (h : x ≤ y) : 0 ≤ -x + y := by linarith only [h]
  rcases le_total s t with le | le
  · exact image_le_of_deriv_right_le_deriv_boundary (B := g)
      (fc.mono (Icc_subset_Icc hs.1 le_rfl))
      (fun x hx => df x (Ico_subset_Ico hs.1 le_rfl hx)) le_rfl continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun _ hx => np (alpha_mono e E hs
        ⟨hs.1.trans hx.1, hx.2.le⟩ hx.1)) ⟨le, ht.2⟩
  · exact image_le_of_deriv_right_le_deriv_boundary (f := fun _ => f t)
      continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) (le_refl (f t))
      (fc.mono (Icc_subset_Icc ht.1 hs.2))
      (fun x hx => df x (Ico_subset_Ico ht.1 hs.2 hx))
      (fun _ hx => nn (alpha_mono e E
        ⟨ht.1.trans hx.1, hx.2.le.trans hs.2⟩ hs hx.2.le)) ⟨le, le_rfl⟩

theorem length_eq_of_alpha {E F : Win v d A} {s} (hs : s ∈ Icc 0 d)
    (h : ∀ t ∈ Ico s d, alpha e E t = alpha e F t) :
    length e E s = length e F s := by
  have c := ((continuousOn_length e E).sub (continuousOn_length e F)).mono
    (Icc_subset_Icc hs.1 le_rfl)
  have := constant_of_has_deriv_right_zero c (fun t ht => by
    have ht' := Ico_subset_Ico hs.1 le_rfl ht
    simpa only [h t ht, sub_self] using
      (hasDeriv_length e E ht').sub (hasDeriv_length e F ht')) d ⟨hs.2, le_rfl⟩
  simpa [length_end, sub_eq_zero] using this.symm

theorem alpha_via {f : ℝ → ℝ} {r s : ℝ} (hs : s ∈ Ico 0 d)
    (hf : HasDerivWithinAt f r (Ici s) s)
    (h : ∀ t ∈ Icc s d, length e E t = f t) :
    -alpha e E s = r := by
  have hh : HasDerivWithinAt (length e E) r (Ici s) s :=
    hf.congr_of_eventuallyEq_of_mem
      (mem_of_superset (Icc_mem_nhdsGE hs.2) fun t ht => h t ht) self_mem_Ici
  rw [← hh.derivWithin (uniqueDiffWithinAt_Ici _),
    (hasDeriv_length e E hs).derivWithin (uniqueDiffWithinAt_Ici _)]

theorem alpha_cap {s t} (ht : t ∈ Ico 0 d) (h : s ≤ t) :
    alpha e (E ⊓ mark v d A s) t = alpha e E t :=
  neg_injective (alpha_via e _ ht (hasDeriv_length e E ht)
    fun _ hu => length_cap e E (h.trans hu.1) hu.2)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar
