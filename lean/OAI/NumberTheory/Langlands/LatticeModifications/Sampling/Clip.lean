module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-! Clipping of extended values for sampling and limit procedures. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

def clip (m : ℝ) (x : EReal) : ℝ :=
  (min (m:EReal) x).toReal

variable {m a : ℝ} {x : EReal}

lemma coe_clip (hx : x ≠ ⊥) :
    (clip m x : EReal) = min (m:EReal) x := by
  rw [clip, EReal.coe_toReal]
  · exact ((min_le_left ..).trans_lt (EReal.coe_lt_top _)).ne
  · exact (lt_min (EReal.bot_lt_coe _) (bot_lt_iff_ne_bot.mpr hx)).ne'

lemma le_clip (hx : x ≠ ⊥) :
    a ≤ clip m x ↔ a ≤ m ∧ (a : EReal) ≤ x := by
  rw [← EReal.coe_le_coe_iff, coe_clip hx, le_min_iff, EReal.coe_le_coe_iff]

lemma lt_clip (hx : x ≠ ⊥) :
    a < clip m x ↔ a < m ∧ (a : EReal) < x := by
  rw [← EReal.coe_lt_coe_iff, coe_clip hx, lt_min_iff, EReal.coe_lt_coe_iff]

lemma clip_le (hx : x ≠ ⊥) : clip m x ≤ m :=
  ((le_clip hx).mp le_rfl).1

lemma clip_le_self (hx : x ≠ ⊥) : (clip m x : EReal) ≤ x :=
  ((le_clip hx).mp le_rfl).2

lemma clip_eq_of_lt (hx : x ≠ ⊥) (h : clip m x < m) : (clip m x : EReal) = x := by
  rw [coe_clip hx, min_eq_right]
  by_contra! h'
  exact h.not_ge ((le_clip hx).mpr ⟨le_rfl,h'.le⟩)

lemma clip_lt (hx : x ≠ ⊥) :
    clip m x < a ↔ m < a ∨ x < a := by
  rw [← EReal.coe_lt_coe_iff, coe_clip hx, min_lt_iff, EReal.coe_lt_coe_iff]

@[simp] lemma clip_coe (m a : ℝ) : clip m a = min m a := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_clip (EReal.coe_ne_bot _), le_min_iff, EReal.coe_le_coe_iff]

@[simp] lemma clip_top (m : ℝ) : clip m ⊤ = m := by
  rw [clip,min_eq_left le_top,EReal.toReal_coe]

lemma lsc_clip {T : Type*} [TopologicalSpace T] {v : T → EReal}
    (hv : LowerSemicontinuous v) (hne : ∀ t, v t ≠ ⊥) (m : ℝ) :
    LowerSemicontinuous (fun t => clip m (v t)) := by
  intro t b hb
  have hb := (lt_clip (hne t)).mp hb
  exact (hv t b hb.2).mono fun s hs => (lt_clip (hne _)).mpr ⟨hb.1,hs⟩

lemma clip_sub {b : ℝ} (hx : x ≠ ⊥) :
    clip m (x - b) = clip (m+b) x - b := by
  induction x
  · contradiction
  · rw [← EReal.coe_sub, clip_coe, clip_coe, ← min_sub_sub_right, add_sub_cancel_right]
  · simp

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
