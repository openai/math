module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Chart.ChartLemma
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Clip.Defect

/-!
# Window readings

The sign convention throughout: *image* actions subtract a reading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


variable {L X : Type} [Lattice L] [Ranked L] [Window L]
variable [TopologicalSpace X] {o : L} {m : Mean X}

/-- Certificate of a reading. -/
structure Reads (C : Chart o m) (F : Clip L) (f : X → ℝ) : Prop where
  tight : F.Tight
  moves : C.Moves F.action (-f)

namespace Reads

variable {C : Chart o m} {F G : Clip L} {x : L} {f g : X → ℝ}

theorem forward (hf : Reads C F f) (hx : C.reads x g) :
    C.reads (F.action x) (g-f) := hf.moves.forward hx

theorem backward (hf : Reads C F f) (hx : C.reads x g) :
    C.reads (F.action⁻¹ x) (g+f) := by simpa using hf.moves.backward hx

theorem plus (hf : Reads C F f) : C.reads (F.action⁻¹ o) f := by
  simpa using hf.backward C.base

theorem minus (hf : Reads C F f) : C.reads (F.action o) (-f) := by
  simpa using hf.forward C.base

theorem continuous (hf : Reads C F f) : Continuous f := C.continuous hf.plus

theorem unique (hf : Reads C F f) (hg : Reads C F g) : f = g :=
  (C.eq_iff hf.plus hg.plus).mp rfl

theorem one : Reads C 1 0 :=
  ⟨.one, by rw [Clip.action_one, neg_zero]; exact ⟨by simp, by simp⟩⟩


theorem mul (hf : Reads C F f) (hg : Reads C G g) : Reads C (F*G) (f+g) := by
  refine ⟨hf.tight.mul hg.tight, ?_⟩
  rw [hf.tight.action_mul hg.tight]
  constructor
  · intro x h hx
    rw [show h + -(f+g) = h - g - f by abel]
    exact hf.forward (hg.forward hx)
  · intro x h hx
    rw [mul_inv_rev, RelIso.mul_apply, sub_neg_eq_add, ← add_assoc]
    exact hg.backward (hf.backward hx)

theorem list {I} {A : I → Clip L} {s : I → X → ℝ}
    (h : ∀ i, Reads C (A i) (s i)) (l : List I) :
    Reads C (l.map A).prod (l.map s).sum := by
  induction l with
  | nil => exact one
  | cons i _ ih => simpa using (h i).mul ih

theorem pay (hf : Reads C F f) (a) :
    F.pay o a = m.expect (fun x => max (a - f x) 0) := by
  rw [hf.tight.models.pay, C.gap_eq (C.shift hf.minus a) C.base]
  exact m.congr fun x => congrArg (max · 0) (by simp only [Pi.neg_apply, Pi.zero_apply]; ring)

/-- Cocycles, also off the chart. -/
theorem rank (hf : Reads C F f) (x : L) :
    rk (F.action x) = rk x - m.expect f := by
  have hm := hf.tight.models
  have a := C.rk_eq hf.minus
  rw [show m.expect (-f) = -m.expect f from m.expect_neg _] at a
  have b := hm.gap_map x o
  have c := hm.gap_map o x
  unfold gap at b c
  rw [inf_comm, inf_comm o] at c
  linarith


theorem nonneg (hf : Reads C F f) : 0 ≤ f :=
  fun x => neg_nonpos.mp ((C.le_iff hf.minus C.base).mp (hf.tight.models.act_le _) x)

theorem tightAt_iff (hf : Reads C F f) (a) : F.TightAt o a ↔ ∀ x, f x ≤ a := by
  rw [hf.tight.tightAt_iff, C.le_iff (C.shift C.base _) hf.minus]
  exact forall_congr' fun x => by simp

theorem pre (hf : Reads C F f) {y : L} {h : X → ℝ}
    (hx : C.reads x g) (hy : C.reads y h) :
    C.reads (F.pre x y) ((g+f) ⊓ h) := by
  rw [hf.tight.models.pre_eq]
  exact C.inf (hf.backward hx) hy

theorem img (hf : Reads C F f) {y : L} {h : X → ℝ}
    (hx : C.reads x g) (hy : C.reads y h) :
    C.reads (F.img x y) ((g-f) ⊔ h) := by
  rw [hf.tight.models.img_eq]
  exact C.sup (hf.forward hx) hy

theorem le_of_pre (hf : Reads C F f) (hg : Reads C G g)
    (h : ∀ y, F.pre o y ≤ G.pre o y) : f ≤ g := by
  apply (C.le_iff hf.plus hg.plus).mp
  specialize h (F.action⁻¹ o)
  rw [hf.tight.models.pre_eq, hg.tight.models.pre_eq, inf_idem] at h
  exact h.trans inf_le_left

end Reads

/-- Joint law in terms of pay. -/
structure Recorded {K : Type} (o : L) (F : K → Clip L)
    (m : Mean X) (s : K → X → ℝ) : Prop where

  continuous (i : K) : Continuous (s i)
  pay (l : List K) (a : ℝ) : (l.map F).prod.pay o a =
    m.expect (fun x => max (a - (l.map s).sum x) 0)

theorem recorded {C : Chart o m} {K} {F : K → Clip L} {s : K → X → ℝ}
    (h : ∀ i, Reads C (F i) (s i)) : Recorded o F m s where
  continuous i := (h i).continuous
  pay l a := (Reads.list h l).pay a

theorem blend_in_chart (C : Chart o m) {x y z : L} {f g h : X → ℝ}
    (hx : C.reads x f) (hy : C.reads y g) (hz : C.reads z h)
    (t : Fraction) (e : ∀ u, g u = (1-t.val)*f u+t.val*h u) :
    blend t x z = y := by
  apply le_antisymm
  · refine (blend_le t).mpr fun s => ?_
    rw [C.le_iff (C.inf (C.shift hx _) (C.shift hz _)) hy]
    intro u
    rw [Pi.inf_apply, e u]
    apply inf_le_iff.mpr
    by_cases d : s ≤ h u - f u
    · left
      linarith [mul_le_mul_of_nonneg_left d t.property.1.le]
    · right
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge d) (sub_nonneg.mpr t.property.2.le)]
  · refine (le_blend t).mpr fun s => ?_
    rw [C.le_iff hy (C.sup (C.shift hx _) (C.shift hz _))]
    intro u
    rw [Pi.sup_apply, e u]
    apply le_sup_iff.mpr
    by_cases d : h u - f u ≤ s
    · left
      linarith [mul_le_mul_of_nonneg_left d t.property.1.le]
    · right
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge d) (sub_nonneg.mpr t.property.2.le)]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
