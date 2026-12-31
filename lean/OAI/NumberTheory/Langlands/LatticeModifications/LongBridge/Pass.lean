module

public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.Bundle

import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.DepthBasic

/-! The formal windows of an indefinitely deep object.

Here we construct at the level of the ambient category. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Pass

variable {C : Ac} [Abel C] [Tau C] (X : C) {s t : ℝ}

abbrev slab (X : C) (s : ℝ) := (tau s X).range

lemma slab_nonpos (hs : s ≤ 0) : slab X s = ⊤ := by
  unfold slab
  rw [tau_nonpos hs]
  exact top_unique fun x _ => ⟨x, Mor.aid_apply x⟩

lemma slab_add (hs : 0 ≤ s) (ht : 0 ≤ t) :
    slab X (s+t) = (tau t X).push (slab X s) := by
  unfold slab
  rw [tau_add hs ht, Mor.range_seq]

lemma slab_mono (h : s ≤ t) : slab X t ≤ slab X s := by
  rcases le_total s 0 with hs|hs
  · rw [slab_nonpos X hs]; exact le_top
  unfold slab
  rw [← sub_add_cancel t s, tau_add (sub_nonneg.mpr h) hs]
  exact Mor.range_seq_le _ _

abbrev room (X : C) (s : ℝ) := (slab X s).quot

abbrev cut (X : C) (s : ℝ) : Mor X (room X s) := (slab X s).proj

def Deep (X : C) : Prop :=
  ∀ s t : ℝ, (tau t X).ker ≤ slab X s

lemma cut_epic (s : ℝ) : (cut X s).Epic := Sb.proj_epic _

lemma ker_cut (s : ℝ) : (cut X s).ker = slab X s := Sb.ker_proj _

def send (h : s ≤ t) : Mor (room X t) (room X s) :=
  (slab X t).desc (cut X s) (by rw [ker_cut]; exact slab_mono X h)

lemma cut_send (h : s ≤ t) : cut X t ≫ₐ send X h = cut X s :=
  Sb.proj_desc _ _ _

lemma exact_send (h : s ≤ t) : ExactA (tau s (room X t)) (send X h) := by
  rw [ExactA.iff_range, ← (cut_epic X t).range_seq, ← tau_nat, Mor.range_seq]
  change (cut X t).push (slab X s) = _
  rw [← ker_cut, ← cut_send X h, Mor.ker_seq, Mor.push_pull,
    (cut_epic _ _).range, inf_top_eq]

lemma Deep.pull {X : C} (hx : Deep X) (h : s ≤ t) :
    (tau (t-s) X).pull (slab X t) = slab X s := by
  rcases le_total s 0 with hs|hs
  · rw [slab_nonpos X hs]
    apply top_unique
    intro x _
    exact slab_mono X (show t ≤ t - s by simpa using hs)
      (show tau (t-s) X x ∈ slab X (t-s) from ⟨_,rfl⟩)
  have : slab X t = (tau (t-s) X).push (slab X s) := by
    rw [← slab_add X hs (sub_nonneg.mpr h), add_sub_cancel]
  rw [this, Mor.pull_push, sup_eq_left.mpr (hx _ _)]

lemma send_prefix (hx : Deep X) (h : s ≤ t) :
    ∃ g, send X h ≫ₐ g = tau (t-s) (room X t) ∧ g.Monic := by
  let f := tau (t-s) X ≫ₐ cut X t
  have he : f.ker = slab X s := by rw [Mor.ker_seq, ker_cut, hx.pull h]
  let g := (slab X s).desc f he.ge
  have hq : cut X s ≫ₐ g = f := Sb.proj_desc _ _ _
  refine ⟨g, (cut_epic X t).cancel.mp ?_, Mor.monic_iff_ker.mpr ?_⟩
  · rw [← Mor.seq_assoc, cut_send, hq, ← tau_nat]
  · rw [← inf_top_eq g.ker, ← (cut_epic X s).range, ← Mor.push_pull,
      ← Mor.ker_seq, hq, he.trans (ker_cut X s).symm]
    exact bot_unique (by rintro _ ⟨_, hx, rfl⟩; exact hx)

def tower (hx : Deep X) : FB C := show FB.Tower C from {
  obj := room X
  down := send X
  trans := fun {a b c} h k =>
    (cut_epic X c).cancel.mp (by rw [← Mor.seq_assoc, cut_send, cut_send, cut_send])
  epic := fun {s t} h =>
    Mor.Epic.of_seq (f := cut X t) (by rw [cut_send]; exact cut_epic _ _)
  exact := exact_send X
  prefix_exists := send_prefix X hx
}

end Pass

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
