module

public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.LMS.RestrictSlot.RestrictSlot
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Restriction and disintegration

Operations of restriction (as detected by sum/shear) commute with evaluation a.e.,
and for good pairs they commute everywhere.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
    {s : A.Same B} {σ : s.sum.Iso s.sum}
    {y : S B} {r : S A}

private theorem slot_countable {u : S A} (hu : RestrictSlot s σ y u)
    (h : ∀ n : ℕ, let x := shift (0 : S A) n
         S.sum s (x ⊓ r) y = S.sum s x y ⊓ S.act σ (S.sum s x y)) :
    r = u := by
  have t (a : S A) : Tendsto (fun n : ℕ => shift 0 n ⊓ a) atTop (nhds a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Function.comp_def, ← d₂_inf_sq, ← dist_eq_d₂, Real.sqrt_sq dist_nonneg,
      Real.sqrt_zero] using ((tendsto_sqGap_shift a 0).comp tendsto_natCast_atTop_atTop).sqrt
  refine tendsto_nhds_unique (t r) ((t u).congr fun n => ?_)
  exact ((S.sum_inj s).mp ((hu _).trans (h n).symm)).1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → LMS C}

lemma Disintegration.rep_slot (d : Disintegration S μ L)
    {f : (i : Ω) → L i A} (h : RestrictSlot s σ y r)
    (hf : ∀ i, RestrictSlot s σ (d.rep y i) (f i)) :
    ∀ᵐ i ∂μ, d.rep r i = f i := by
  have h' (n : ℕ) :
      ∀ᵐ i ∂μ, let x := shift (0 : L i A) n
        (L i).sum s (x ⊓ d.rep r i) (d.rep y i) =
          (L i).sum s x (d.rep y i) ⊓ (L i).act σ ((L i).sum s x (d.rep y i)) := by
    have hx := (d.rel_zero A).shift n
    have hu := hx.sum (d.rel_rep y) s
    exact (((hx.inf (d.rel_rep r)).sum (d.rel_rep y) s).eq_iff (hu.inf (hu.act σ))).mp (h _)
  filter_upwards [ae_all_iff.mpr h'] with i hi using slot_countable (hf i) hi

variable [TopologicalSpace Ω]

lemma Sections.rep_slot_exact (d : Sections S μ L)
    (hy : d.Good y) (hr : d.Good r)
    (i : Ω) {u : L i A} (h : RestrictSlot s σ y r)
    (hu : RestrictSlot s σ (d.rep y i) u) :
    d.rep r i = u := by
  apply slot_countable hu
  intro n
  dsimp only
  have hx := (d.good_zero A).shift n
  replace h := congrArg (fun z => d.rep z i) (h (shift 0 n))
  rw [(hx.inf hr).rep_sum hy, hx.rep_inf hr,
    (hx.sum hy s).rep_inf ((hx.sum hy s).act σ), (hx.sum hy s).rep_act, hx.rep_sum hy,
    (d.good_zero A).rep_shift, d.rep_zero_exact] at h
  exact h

end OAI.NumberTheory.Langlands.LMS
