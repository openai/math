module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stress
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Cut-depth profiles

We can test at all framed representatives of an input (including all
applicable chart tests); only need to control the readings to limited
precision and for tests under a stop. We express readings by norm
of a lift, for natural-log depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set

structure Meter (X : Type) (r : ℕ) where
  read : X → Fin r → ℝ
  le_one : ∀ x i, read x i ≤ 1

namespace Meter

variable {X : Type} {r : ℕ} (M : Meter X r) (u : X → ℝ) (b : ℝ)

def Pass (t : Fin r → ℝ) (x : X) : Prop :=
  ∀ i, M.read x i ≤ Real.exp (- t i)

def Tight (t : Fin r → ℝ) (x : X) : Prop :=
  ∀ i, M.read x i = Real.exp (- t i)

def pool (t : Fin r → ℝ) : Set ℝ :=
  insert b (u '' {x | M.Pass t x})

/-- Stopped profile (real-valued potentials). -/
def F (t : Fin r → ℝ) : ℝ := sInf (M.pool u b t)

lemma pass_zero (x : X) : M.Pass 0 x := fun i => by simpa using M.le_one x i

variable {M} {t t' : Fin r → ℝ} {x : X}

lemma Tight.pass (h : M.Tight t x) : M.Pass t x :=
  fun i => (h i).le

lemma Pass.smaller (h : M.Pass t' x) (ht : t ≤ t') : M.Pass t x :=
  fun i => (h i).trans (Real.exp_le_exp.mpr (neg_le_neg (ht i)))

variable {b u}

lemma bound (hu : BddBelow (range u)) : BddBelow (M.pool u b t) :=
  (hu.mono (image_subset_range ..)).insert _

lemma le_F {z : ℝ} (hb : z ≤ b)
    (h : ∀ x, M.Pass t x → u x < b → z ≤ u x) : z ≤ M.F u b t := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact hb
  rcases lt_or_ge (u x) b with hxb|hxb
  · exact h x hx hxb
  · exact hb.trans hxb

lemma find {z : ℝ} (hz : M.F u b t < z) (hb : M.F u b t < b) :
    ∃ x, M.Pass t x ∧ u x < b ∧ u x < z := by
  by_contra! bad
  exact (lt_min hz hb).not_ge (le_F (min_le_right ..)
    fun x hx hl => (min_le_left ..).trans (bad x hx hl))

section
variable (M)
variable (hu : BddBelow (range u))
include hu

lemma stop (b t) : M.F u b t ≤ b :=
  csInf_le (bound hu) (mem_insert ..)

lemma F_le (b) (h : M.Pass t x) : M.F u b t ≤ u x :=
  csInf_le (bound hu) (Or.inr ⟨_,h,rfl⟩)

lemma monotone (b) : Monotone (M.F u b) :=
  fun _ _ ht => le_F (M.stop hu ..) (fun _ hx _ => M.F_le hu _ (hx.smaller ht))

end

/-- Infimum can be computed with exact depths on interior tests. -/
def Accurate (M : Meter X r) (vg : ℝ → Prop) (C : Cone r) (u : X → ℝ) (b : ℝ) : Prop :=
  ∀ t, C.Level r t → (∀ i, vg (t i)) → ∀ z, M.F u b t < z → z ≤ b →
    ∃ x, M.Tight t x ∧ u x < z

/-- Real profile conclusion for stress (includes exact-depth computation). -/
def Sound (M : Meter X r) (vg : ℝ → Prop) (C : Cone r) (q : ℝ) (u : X → ℝ) (b : ℝ) : Prop :=
  Stress C q (M.F u b) ∧ M.Accurate vg C u b

end Meter
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
