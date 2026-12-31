module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AbelEnd
public import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Chip.Monomial
import Mathlib.Tactic.Linarith

/-!
# Applying the box bound to a measured category

We measure the defect of an operator on a subobject of a wire.
We allow piecewise estimates by subobject sums.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chip

open scoped Ac

variable {C : Ac} [Abel C] {X Y : C}

/-- Cost in rank of adjoining pushed image. -/
theorem cost_eq (ℓ : Length C ℝ) (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    ℓ.sb (V ⊔ f.push U) - ℓ.sb V =
      ℓ.sb U - ℓ.sb (U ⊓ f.pull V) := by
  have hm := ℓ.modular V (f.push U)
  have hp := ℓ.sb_push_add f (U ⊓ f.pull V)
  rw [Mor.push_inf_pull, inf_comm (f.push U), inf_assoc,
    inf_eq_right.mpr (f.ker_le_pull V)] at hp
  linarith [ℓ.sb_push_add f U]

variable {R : Type*} [CommRing R]
variable (φ : R →+* Mor X X) (U : Sb X)
variable (hu : ∀ r, (φ r).push U ≤ U)

include hu

/-- Annihilator into a subobject. -/
def ann (V : Sb X) : Ideal R where
  carrier := {r | (φ r).push U ≤ V}
  zero_mem' := by
    change (φ 0).push U ≤ V
    rw [map_zero, Mor.zero_push]
    exact bot_le
  add_mem' {r s} hr hs := by
    change (φ (r+s)).push U ≤ V
    rw [map_add, Mor.push_le_iff]
    intro x hx
    rw [Mor.mem_pull, Mor.add_apply]
    exact V.add_mem (Mor.push_le_iff.mp hr hx) (Mor.push_le_iff.mp hs hx)
  smul_mem' s r hr := by
    change (φ (s*r)).push U ≤ V
    rw [mul_comm, map_mul, Mor.mul_def, Mor.seq_push]
    exact ((φ r).push_mono (hu s)).trans hr

theorem ann_grow (ℓ : Length C ℝ) (x y : R) (V : Sb X) (r : R)
    (hrx : r * x ∈ ann φ U hu V) (hry : r * y ∈ ann φ U hu V) :
    ∃ V', ann φ U hu V ≤ ann φ U hu V' ∧ r ∈ ann φ U hu V' ∧
      ℓ.sb U - ℓ.sb V ≤ ℓ.sb U - ℓ.sb V' +
        (ℓ.sb U - ℓ.sb ((φ x).push U ⊔ (φ y).push U)) := by
  refine ⟨V ⊔ (φ r).push U, ?_, le_sup_right (a := V) (b := (φ r).push U), ?_⟩
  · intro s hs
    change (φ s).push U ≤ V ⊔ _; exact le_trans hs le_sup_left
  have incl (t : R) (ht : r * t ∈ ann φ U hu V) :
      (φ t).push U ≤ U ⊓ (φ r).pull V := by
    change (φ (r*t)).push U ≤ V at ht
    rw [map_mul, Mor.mul_def, Mor.seq_push, Mor.push_le_iff] at ht
    exact le_inf (hu t) ht
  have := ℓ.sb_mono (sup_le (incl _ hrx) (incl _ hry))
  linarith [cost_eq ℓ (φ r) U V]

/-- If `x^a`, `y^b` act by zero, then any sum `z` of distinct
monomials in `x,y` with unit coefficients has loss bounded by
the weighted degree (weights `b,a`) of any of the monomials,
times the length modulo the actions of `x` and `y`.

`z` here is an endomorphism given on `U` by such a sum; it
suffices that its image contains the image of the sum. -/
public theorem box_loss
    (ℓ : Length C ℝ) (z : Mor X X)
    {x y : R} {a b : ℕ}
    {ι : Type*} {s : Finset ι} {c : ι → R} {d : ι → ℕ × ℕ} {t : ι}
    (hx : (φ (x^a)).push U = ⊥) (hy : (φ (y^b)).push U = ⊥)
    (hz : (φ (∑ i ∈ s, x^(d i).1 * y^(d i).2 * c i)).push U ≤ z.push U)
    (hd : Function.Injective d)
    (hc : ∀ i ∈ s, IsUnit (c i)) (ht : t ∈ s) :
    ℓ.sb U - ℓ.sb (z.push U) ≤
      ((d t).1 * (b:ℝ) + a * ((d t).2:ℝ)) *
        (ℓ.sb U - ℓ.sb ((φ x).push U ⊔ (φ y).push U)) := by
  refine box_bound hd hc ht ?_ (ann φ U hu) (fun V => ℓ.sb U - ℓ.sb V) ?_
    (ann_grow φ U hu ℓ x y) (z.push U)
    (hx.le.trans bot_le) (hy.le.trans bot_le) hz
  · exact sub_nonneg.mpr (ℓ.sb_mono (sup_le (hu x) (hu y)))
  · intro V h
    change (φ 1).push U ≤ V at h
    rw [map_one, Mor.one_def, Mor.aid_push] at h
    exact sub_nonpos.mpr (ℓ.sb_mono h)

omit hu

/-- Measure head length in a model downstairs. -/
public theorem head_length (ℓ : Length C ℝ) (U : Sb X) (x y : Mor X X)
    (f : Mor X Y) (w : Mor Y Y)
    (hx : x.push U = U ⊓ f.ker)
    (hy : y.push U ≤ U) (hw : f.push (y.push U) = w.push (f.push U)) :
    ℓ.sb U - ℓ.sb (x.push U ⊔ y.push U) =
      ℓ.sb (f.push U) - ℓ.sb (w.push (f.push U)) := by
  rw [hx]
  have hm := ℓ.modular (U ⊓ f.ker) (y.push U)
  rw [inf_comm U, inf_assoc, inf_eq_right.mpr hy,
    inf_comm f.ker U, inf_comm f.ker] at hm
  rw [← hw]
  linarith [ℓ.sb_push_add f U, ℓ.sb_push_add f (y.push U)]

variable (ℓ : Length C ℝ) (z : Mor X X)

/-- Loss on a sum of stable subobjects is at most the sum of losses. -/
public theorem loss_sup {u v : Sb X} (hu : z.push u ≤ u) (hv : z.push v ≤ v) :
    ℓ.sb (u ⊔ v) - ℓ.sb (z.push (u ⊔ v)) ≤
      (ℓ.sb u - ℓ.sb (z.push u)) + (ℓ.sb v - ℓ.sb (z.push v)) := by
  rw [Mor.push_sup]
  linarith [ℓ.modular u v, ℓ.modular (z.push u) (z.push v),
    ℓ.sb_mono (inf_le_inf hu hv)]

public theorem loss_sum {ι : Type*} (s : Finset ι) (u : ι → Sb X)
    (hst : ∀ i ∈ s, z.push (u i) ≤ u i) :
    ℓ.sb (s.sup u) - ℓ.sb (z.push (s.sup u)) ≤
      ∑ i ∈ s, (ℓ.sb (u i) - ℓ.sb (z.push (u i))) := by
  classical
  suffices z.push (s.sup u) ≤ s.sup u ∧
      ℓ.sb (s.sup u) - ℓ.sb (z.push (s.sup u)) ≤
        ∑ i ∈ s, (ℓ.sb (u i) - ℓ.sb (z.push (u i))) from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    obtain ⟨h₁, h₂⟩ := ih (fun j hj => hst j (Finset.mem_insert_of_mem hj))
    have hi := hst i (Finset.mem_insert_self ..)
    exact ⟨by rw [Mor.push_sup]; exact sup_le_sup hi h₁,
      (loss_sup ℓ z hi h₁).trans (by gcongr)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Chip
