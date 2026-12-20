module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Grid bootstrap

Joint convexity by inserting one synchronization at a time. Inspired by
coupling arguments in `OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing`
and `OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Joint`, simplified here via a near-infimum argument.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Geo
open scoped Classical

inductive Knot
  | L | R | M
  deriving DecidableEq, Fintype

open Knot

def coord (t : ℝ) : Knot → ℝ
  | L => 0
  | R => 1
  | M => t

lemma coord_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : Knot) : coord t k ∈ Set.Icc 0 1 := by
  cases k
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ht

abbrev Grid (J : Type) := J → Knot

variable {J : Type} {t b : ℝ}

def shave (t : ℝ) (f : Grid J → ℝ) (j : J) (c : ℝ) (k : Knot) (z : Grid J) : ℝ :=
  min (f z) (f (Function.update z j k) + (coord t (z j) - coord t k) * c)

private def pt (s : Finset J) (k : Knot) (j : J) : Knot := if j ∈ s then k else M

private def avg (t : ℝ) (s : Finset J) (f : Grid J → ℝ) :=
  (1-t) * f (pt s L) + t * f (pt s R)

private lemma choose_shave (ht : t ∈ Set.Ioo 0 1) (s : Finset J) (j : J) (hj : j ∉ s)
    (f : Grid J → ℝ) :
    ∃ c, avg t s (shave t f j c L) ≤ (avg t s f + avg t (insert j s) f) / 2 ∧
      avg t s (shave t f j c R) ≤ (avg t s f + avg t (insert j s) f) / 2 := by
  have a := ht.1
  have b := sub_pos.mpr ht.2
  let h := (avg t s f - avg t (insert j s) f) / 2
  let c := ((1-t) * (f (pt s L) - f (pt (insert j s) L)) - h) / ((1-t)*t)
  have eqn : c * ((1-t)*t) = _ := div_mul_cancel₀ _ (mul_pos b a).ne'
  dsimp only [h, avg] at eqn
  have l k : shave t f j c k (pt s k) ≤ f (pt (insert j s) k) + (t-coord t k)*c := by
    have e : Function.update (pt s k) j k = pt (insert j s) k := by
      funext i
      by_cases hi : i = j
      · subst i; simp [pt]
      simp [pt, hi]
    rw [shave, e, show coord t (pt s k j) = t by simp [pt,hj,coord]]
    exact min_le_right ..
  have r k z : shave t f j c k z ≤ f z := min_le_left ..
  refine ⟨c, ?_, ?_⟩
  · unfold avg
    have l' := l L
    rw [coord] at l'
    linarith only [eqn, mul_le_mul_of_nonneg_left l' b.le,
      mul_le_mul_of_nonneg_left (r L (pt s R)) a.le]
  · unfold avg
    have l' := l R
    rw [coord] at l'
    linarith only [eqn, mul_le_mul_of_nonneg_left l' a.le,
      mul_le_mul_of_nonneg_left (r R (pt s L)) b.le]

/-- If a predicate propagates by joining any two opposite shaves
(at one slope in one coordinate) then it propagates from center-height
control to interpolated-endpoint-height control. -/
lemma bootstrap [Fintype J] (ht : t ∈ Set.Ioo 0 1)
    (Good : (Grid J → ℝ) → Prop)
    (base : ∀ f, f (fun _ => M) < b → Good f)
    (split : ∀ f j c, Good (shave t f j c L) → Good (shave t f j c R) → Good f)
    (f : Grid J → ℝ)
    (hf : (1-t) * f (fun _ => L) + t * f (fun _ => R) < b) :
    Good f := by
  suffices aux : ∀ s f, ¬Good f → b ≤ avg t s f by
    by_contra hd
    refine hf.not_ge ?_
    have p (k) : pt Finset.univ k = (fun _ : J => k) := by ext; simp [pt]
    simpa only [avg, p] using aux Finset.univ f hd
  clear hf f
  intro s
  induction s using Finset.induction with
  | empty =>
    intro f hf
    have p (k) : pt ∅ k = (fun _ : J => M) := by ext; simp [pt]
    simpa [avg, p, ← add_mul] using le_of_not_gt (mt (base f) hf)
  | @insert j s hj ih =>
    intro f hf
    let A := avg t s '' {g | ¬ Good g ∧ g ≤ f}
    have hn : A.Nonempty := ⟨_,f, ⟨hf,le_rfl⟩, rfl⟩
    have low : ∀ x ∈ A, b ≤ x := by rintro _ ⟨g,hg,rfl⟩; exact ih g hg.1
    suffices 2 * sInf A - avg t (insert j s) f ≤ sInf A by
      linarith [le_csInf hn low]
    apply le_csInf hn
    rintro _ ⟨g,⟨ng,hg⟩,rfl⟩
    obtain ⟨c,hL,hR⟩ := choose_shave ht s j hj g
    have bound (k) (nk : ¬Good (shave t g j c k)) : sInf A ≤ avg t s (shave t g j c k) :=
      csInf_le ⟨b, fun _ => low _⟩ ⟨_, ⟨nk, fun z => le_trans (min_le_left ..) (hg z)⟩, rfl⟩
    have mono : avg t (insert j s) g ≤ avg t (insert j s) f :=
      add_le_add (mul_le_mul_of_nonneg_left (hg _) (sub_nonneg.mpr ht.2.le))
        (mul_le_mul_of_nonneg_left (hg _) ht.1.le)
    by_cases h : Good (shave t g j c L)
    · linarith only [hR,mono,bound R (mt (split g j c h) ng)]
    · linarith only [hL,mono,bound L h]

end OAI.NumberTheory.RankCircuits.Geo
