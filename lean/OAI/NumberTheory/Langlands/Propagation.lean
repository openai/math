module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Order
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
public import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeClean
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Display propagates

Arrow display at all endpoints implies display in slots, and preservation
under reindexing. Likewise robustness. Uses clean-test criteria (`SpreeClean`)
and the gap order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Cloud

variable {A B : Cloud} {F} (s : A.Spree B F)

namespace Test

variable (t : A.Test)

lemma sp_gap_le : (t.sp s).gap ≤ s.scale * t.gap := by
  have h := (len B.C).sb_mono (s.sp_inf_le t.p t.q)
  rw [Spree.len_sp] at h
  change _ - (len B.C).sb (s.sp t.p ⊓ s.sp t.q) ≤ _
  rw [gap, mul_sub, ← s.len_sp]
  exact sub_le_sub_left h _

lemma clean_iff : s.Clean t.p t.q ↔ (t.sp s).gap = s.scale * t.gap := by
  unfold gap
  dsimp only [sp]
  rw [mul_sub, ← s.len_sp, ← s.len_sp, sub_right_inj, eq_comm]
  exact ⟨congrArg _, (len_faithful B.C).sb_eq (s.sp_inf_le t.p t.q)⟩

end Test

end Cloud

namespace ArithmeticShtukas.Display

open Cloud Wires

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}


namespace Rig

variable (R : Rig S a U) {T : Cloud} {F : AF R.actor.N T.N}

/-- Clean tests at endpoints propagate to `s`. -/
def Receives (s : R.actor.Spree T F) : Prop :=
  ∀ (t : R.actor.Test), (∀ z, (R.ep z).Clean t.p t.q) → s.Clean t.p t.q

variable {R} {s : R.actor.Spree T F} {d : ℝ} {X Y : R.actor.N}
variable {f : Mor (R.actor.W.eval d X) (R.actor.W.eval d Y)}

lemma Receives.clean (h : R.Receives s) {p q : Sb (R.actor.W.eval d X)}
    (hp : ∀ z, (R.ep z).Clean p q) : s.Clean p q :=
  h ⟨d, X, p, q⟩ hp

lemma Receives.print (h : R.Receives s) (hf : R.Displayed d f) : s.Print d f :=
  Spree.print_iff_clean.mpr (h.clean fun z => Spree.print_iff_clean.mp (hf z))

lemma Receives.covers (h : R.Receives s) (hf : R.Robust d f) : s.Covers d f :=
  Spree.covers_iff_clean.mpr
    ⟨h.print hf.displayed, h.clean fun z => (Spree.covers_iff_clean.mp (hf z)).2⟩

lemma receives_of_compare (scale : ∀ z, (R.ep z).scale = 1)
    (h : ∀ t : R.actor.Test, ∃ z, s.scale * (t.sp (R.ep z)).gap ≤ (t.sp s).gap) :
    R.Receives s := by
  intro t ht
  obtain ⟨z, hz⟩ := h t
  rw [(t.clean_iff _).mp (ht z), scale, one_mul] at hz
  exact (t.clean_iff _).mpr (le_antisymm (t.sp_gap_le _) hz)

end Rig

namespace Slide.Valid

variable [ExtensionKit.{0,0}] [B.Central] [U.CI] {Lid : Slide S a} {P : Pod B D}
variable (h : Lid.Valid P)
include h

lemma receives_slot {K} (s : Shot S a U K) :
    (Lid.rig U).Receives ((Lid.rig U).slot s) := by
  refine Rig.receives_of_compare (h.holds U).ep_scale fun t => ?_
  obtain ⟨z, hz⟩ := h.one_compare t s
  use z
  rw [(h.holds U).slot_scale]
  exact (le_div_iff₀' s.pos).mp hz

variable {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U)

lemma receives_reindex (z : a.Ends J) :
    (Lid.rig U).Receives ((Lid.incl r).spree.seq ((Lid.rig W).ep z)) := by
  refine Rig.receives_of_compare (h.holds U).ep_scale fun t => ?_
  obtain ⟨y, hy⟩ := h.replay (fun _ : Unit => t) r z
  use y
  rw [Spree.seq_scale, (h.holds W).ep_scale, Emb.spree_scale, one_mul, one_mul]
  exact (hy ()).ge

variable {d : ℝ} {X Y : (Lid.rig U).actor.N}
variable {f : Mor ((Lid.rig U).actor.W.eval d X) ((Lid.rig U).actor.W.eval d Y)}

lemma displayed_incl (hf : (Lid.rig U).Displayed d f) :
    (Lid.rig W).Displayed d ((Lid.incl r).arr f) :=
  fun z => ((Lid.incl r).rel_arr f).then_print_iff.mp ((h.receives_reindex r z).print hf)

lemma robust_incl (hf : (Lid.rig U).Robust d f) :
    (Lid.rig W).Robust d ((Lid.incl r).arr f) :=
  fun z => (((Lid.incl r).rel_arr f).then_covers_iff ((Lid.incl r).covers f)).mp
    ((h.receives_reindex r z).covers hf)

end Slide.Valid
end ArithmeticShtukas.Display
end OAI.NumberTheory.Langlands
