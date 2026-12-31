module

public import OAI.CategoryTheory.Langlands.FBWin
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Saturated subbundles

We characterize saturated subbundles by intersection and projection on
subwindows, and construct the resulting strict short exact sequence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]
variable {A B Z : FB C}

/-- A system of saturated subobjects of a formal bundle. -/
structure Saturated (S : ∀ d, Sb (win d B)) : Prop where
  /-- Intersection with the prefix. -/
  pull_up {d e : ℝ} (h : d ≤ e) : (up B h).pull (S e) = S d
  /-- Divisibility: every element comes from the longer window. -/
  push_down {d e : ℝ} (h : d ≤ e) : (down B h).push (S e) = S d

theorem push_down_range (f : Mor A B) {d e : ℝ} (h : d ≤ e) :
    (down B h).push ((win e).map f).range = ((win d).map f).range := by
  rw [← Mor.range_seq, ← down_nat, (epic_down _ _).range_seq]

theorem pull_up_ker (f : Mor A B) {d e : ℝ} (h : d ≤ e) :
    (up A h).pull ((win e).map f).ker = ((win d).map f).ker := by
  rw [← Mor.ker_seq, up_nat, (monic_up _ _).ker_seq]

open Mor

theorem Mor.StrictMono.saturated {i : Mor A B} (hi : i.StrictMono) :
    Saturated (fun d => ((win d).map i).range) where
  push_down := push_down_range i
  pull_up {d e} h := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hty : tau d (win e A) y = 0 := hi e (by
        rw [← seq_apply, tau_nat, seq_apply, hy, Mor.map_zero,
          (exact_up_tau _ _).apply_eq_zero])
      obtain ⟨z, rfl⟩ := (exact_up_tau A h).exists_of_eq_zero hty
      refine ⟨z, monic_up B h ?_⟩
      rwa [← seq_apply, ← up_nat, seq_apply]
    · rintro ⟨z, rfl⟩
      exact ⟨up A h z, by rw [← seq_apply, up_nat, seq_apply]⟩

theorem Mor.StrictEpi.saturated {p : Mor A B} (hp : p.StrictEpi) :
    Saturated (fun d => ((win d).map p).ker) where
  pull_up := pull_up_ker p
  push_down {d e} h := by
    ext y
    rw [mem_ker]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← seq_apply, down_nat, seq_apply, mem_ker.mp hx, Mor.map_zero]
    · intro hy
      obtain ⟨x, rfl⟩ := epic_down A h y
      rw [← seq_apply, down_nat, seq_apply] at hy
      obtain ⟨z, hz⟩ := (exact_tau_down B h).exists_of_eq_zero hy
      obtain ⟨w, rfl⟩ := hp e z
      refine ⟨x - tau d (win e A) w, ?_, ?_⟩
      · rw [mem_ker, Mor.map_sub, ← seq_apply, tau_nat, seq_apply, hz, sub_self]
      · rw [Mor.map_sub, (exact_tau_down _ _).apply_eq_zero, sub_zero]

namespace Saturated

variable {S : ∀ d, Sb (win d B)} (H : Saturated S)
include H
variable {d e : ℝ}

theorem down_sends (h : d ≤ e) : (down B h).Sends (S e) (S d) :=
  sends_iff_push.mpr (H.push_down h).le

theorem up_sends (h : d ≤ e) : (up B h).Sends (S d) (S e) :=
  sends_iff_pull.mpr (H.pull_up h).ge

/-- Divisibility of depth images. -/
theorem exists_tau_constrained (h : d ≤ e) {x} (hx : x ∈ S e) (hx' : down B h x = 0) :
    ∃ y ∈ S e, tau d (win e B) y = x := by
  rcases le_total d 0 with hd|hd
  · exact ⟨x, hx, by rw [tau_nonpos hd, aid_apply]⟩
  have k := sub_le_self e hd
  have w : down B k ≫ₐ up B k = tau d _ := by rw [down_up, sub_sub_cancel]
  obtain ⟨z, rfl⟩ := (exact_tau_down B h).exists_of_eq_zero hx'
  rw [← w, seq_apply] at hx
  have hz := (H.pull_up k).le (mem_pull.mpr hx)
  obtain ⟨y, hy, hy'⟩ := (H.push_down k).ge hz
  exact ⟨y, hy, by simp only [← w, seq_apply, hy']⟩

/-- Subbundle of a saturated system. -/
@[instance_reducible] def obj : FB C := FB.Tower.toFB {
  obj d := (S d).obj
  down h := (H.down_sends h).restrict
  trans {a _ _} h k := by
    apply (S a).incl_monic.cancel.mp
    rw [Mor.seq_assoc, Sends.restrict_incl, Sends.restrict_incl, ← Mor.seq_assoc,
      Sends.restrict_incl, Mor.seq_assoc, down_trans]
  epic {d e} h y := by
    obtain ⟨x, hx, hxy⟩ := (H.push_down h).ge ((S d).incl_mem y)
    obtain ⟨w, rfl⟩ := Sb.mem_iff.mp hx
    exact ⟨w, (S d).incl_monic (by rw [Sends.restrict_incl_apply, hxy])⟩
  exact {d e} h x := by
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := H.exists_tau_constrained h ((S e).incl_mem x)
        (by rw [← (H.down_sends h).restrict_incl_apply, hx, Mor.map_zero])
      obtain ⟨z, rfl⟩ := Sb.mem_iff.mp hy
      exact ⟨z, (S e).incl_monic (by rw [← seq_apply, tau_nat, seq_apply, hyx])⟩
    · rintro ⟨y, rfl⟩
      apply (S d).incl_monic
      rw [Mor.map_zero, Sends.restrict_incl_apply]
      rw [← seq_apply (tau d _) _, tau_nat, seq_apply]
      exact (exact_tau_down B h).apply_eq_zero _
  prefix_exists {d e} h := by
    refine ⟨(H.up_sends h).restrict, ?_, ?_⟩
    · apply (S e).incl_monic.cancel.mp
      rw [Mor.seq_assoc, Sends.restrict_incl, ← Mor.seq_assoc,
        Sends.restrict_incl, Mor.seq_assoc, down_up, tau_nat]
    · intro x y hxy
      exact (S d).incl_monic (monic_up B h (by simpa using congrArg (S e).incl.act hxy))
}

/-- Quotient by the saturated system. -/
@[instance_reducible] def quot : FB C := FB.Tower.toFB {
  obj d := (S d).quot
  down h := (H.down_sends h).onQuot
  trans {a b c} h k := by
    apply (S c).proj_epic.cancel.mp
    rw [Sends.proj_onQuot (H.down_sends (h.trans k)), ← Mor.seq_assoc, Sends.proj_onQuot,
      Mor.seq_assoc, Sends.proj_onQuot, ← Mor.seq_assoc, down_trans]
  epic {d e} h y := by
    obtain ⟨y, rfl⟩ := (S d).proj_epic y
    obtain ⟨x, rfl⟩ := epic_down B h y
    exact ⟨_, (H.down_sends h).proj_onQuot_apply x⟩
  exact {d e} h x := by
    constructor
    · obtain ⟨x, rfl⟩ := (S e).proj_epic x
      rw [Sends.proj_onQuot_apply, Sb.proj_eq_zero]
      intro hx
      obtain ⟨y, hy, hyx⟩ := (H.push_down h).ge hx
      obtain ⟨z, hz⟩ := (exact_tau_down B h (x - y)).mp (by rw [Mor.map_sub, hyx, sub_self])
      exact ⟨(S e).proj z, by
        rw [← seq_apply, ← tau_nat, seq_apply, hz, Mor.map_sub, Sb.proj_eq_zero.mpr hy, sub_zero]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := (S e).proj_epic y
      rw [← seq_apply (S e).proj, ← tau_nat, seq_apply, Sends.proj_onQuot_apply,
        (exact_tau_down B h).apply_eq_zero, Mor.map_zero]
  prefix_exists {d e} h := by
    refine ⟨(H.up_sends h).onQuot, ?_, monic_iff.mpr fun x => ?_⟩
    · apply (S e).proj_epic.cancel.mp
      rw [← Mor.seq_assoc, Sends.proj_onQuot, Mor.seq_assoc, Sends.proj_onQuot,
        ← Mor.seq_assoc, down_up, tau_nat]
    · obtain ⟨x, rfl⟩ := (S d).proj_epic x
      rw [Sends.proj_onQuot_apply, Sb.proj_eq_zero, Sb.proj_eq_zero]
      exact fun hx => (H.pull_up h).le hx
}

def incl : Mor H.obj B :=
  FB.mkMor (fun d => (S d).incl) fun h => (H.down_sends h).restrict_incl

def proj : Mor B H.quot :=
  FB.mkMor (fun d => (S d).proj) fun h => (H.down_sends h).proj_onQuot.symm

@[simp] theorem win_incl (d : ℝ) : (win d).map H.incl = (S d).incl := rfl
@[simp] theorem win_proj (d : ℝ) : (win d).map H.proj = (S d).proj := rfl

theorem short : StrictShort H.incl H.proj := fun d => (S d).short

end Saturated

theorem Mor.StrictMono.short {i : Mor A B} (h : i.StrictMono) :
    StrictShort i h.saturated.proj :=
  fun d => ⟨h d, ((win d).map i).exact_range, ((win d).map i).range.proj_epic⟩

theorem Mor.StrictEpi.short {p : Mor A B} (h : p.StrictEpi) :
    StrictShort h.saturated.incl p :=
  fun d => ⟨((win d).map p).ker.incl_monic, ((win d).map p).exact_ker, h d⟩

end OAI.NumberTheory.Langlands
