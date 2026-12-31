module

public import OAI.NumberTheory.Langlands.Law.Ink.Defs
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiproDefs
import Mathlib.Data.Fintype.BigOperators

/-!
# Equations for rank certificates
-/

public section

namespace OAI.NumberTheory.Langlands.Law.Ink

open scoped Ac

variable {A A' C H : Ac.{0}} {X : C} {Y : A} {ι : Type}
variable (k : Ink ι Y) (S : BiAF C A H) (x : ι → Mor X X)

theorem adjoin_map (F : AF C H) (i : Option ι) :
    adjoin (fun j => F.map (x j)) i = F.map (adjoin x i) := by
  cases i
  · exact (F.map_aid X).symm
  · rfl

theorem d_map (j : AF A A') (i : Option ι) :
    (k.map j).d i = j.map (k.d i) := by cases i <;> simp [map, d]

theorem E_idem : k.E S X ≫ₐ k.E S X = k.E S X := by
  unfold E; rw [← S.map_seq, Mor.aid_seq, k.idem]

variable [Fintype ι]

theorem D_eq : k.D S x = k.B S x ≫ₐ k.E S X + (aid _ - k.E S X) := by
  unfold D B eval E
  rw [Mor.sum_seq]
  simp_rw [← S.map_seq, Mor.seq_aid]
  rw [Fintype.sum_option, Fintype.sum_option, add_right_comm (S.map _ (_ ≫ₐ _))]
  refine congrArg₂ (· + ·) ?_ rfl
  change (S.left X).map (_ + _) = _
  rw [AF.map_add, AF.map_sub, AF.map_aid]
  rfl

theorem D_E : k.D S x ≫ₐ k.E S X = k.B S x ≫ₐ k.E S X := by
  rw [D_eq, Mor.add_seq, Mor.seq_assoc, E_idem, Mor.sub_seq, Mor.aid_seq, E_idem,
    sub_self, add_zero]

variable [Abel H] [Measured H]

@[simp] theorem near_zero : k.Near S x 0 ↔ k.Holds S x := by
  simp [Near, Holds, sub_eq_zero]

variable {k S x}

theorem Near.mono {ε δ : ℝ} (h : k.Near S x ε) (le : ε ≤ δ) : k.Near S x δ :=
  ⟨h.1.trans le, h.2.trans le⟩

theorem Holds.isIso (h : k.Holds S x) : (k.D S x).IsIso :=
  (len_faithful H).isIso_iff.mpr ⟨h.2,h.2⟩

private theorem check {Z : H} {E c : Mor Z Z} (he : E ≫ₐ E = E) (hc : c ≫ₐ E = E) :
    (len H).rk c = (len H).rk E ↔ (aid _ - E) ≫ₐ c = 0 := by
  have ker : c.ker ≤ E.ker := by
    intro z hz
    rw [Mor.mem_ker] at hz ⊢
    exact (congrArg (fun m : Mor Z Z => m z) hc).symm.trans
      (by rw [Mor.seq_apply, hz, Mor.map_zero])
  constructor
  · intro eq
    have ke : c.ker = E.ker := (len_faithful H).sb_eq ker (by
      apply add_right_cancel (b := (len H).rk c)
      rw [Length.ker_add_rk, eq, Length.ker_add_rk])
    refine Mor.ext fun z => ?_
    rw [Mor.seq_apply, Mor.zero_apply, ← Mor.mem_ker, ke, Mor.mem_ker, ← Mor.seq_apply,
      Mor.sub_seq, Mor.aid_seq, he, sub_self, Mor.zero_apply]
  · intro hz
    rw [Mor.sub_seq, Mor.aid_seq, sub_eq_zero] at hz
    refine le_antisymm ?_ ((len H).rk_le_of_ker_le ker)
    rw [hz]
    exact (len H).rk_seq_le_left _ _

theorem holds_iff_of_iso (hi : (k.D S x).IsIso) :
    k.Holds S x ↔
      (aid _ - k.E S X) ≫ₐ hi.iso.inv ≫ₐ k.B S x = 0 := by
  have hm : (hi.iso.inv ≫ₐ k.B S x) ≫ₐ k.E S X = k.E S X := by
    rw [Mor.seq_assoc, ← D_E]
    exact hi.iso.inv_hom_seq _
  rw [← check (k.E_idem S) hm, Length.rk_epic_seq _ hi.iso.inv_isIso.epic,
    Holds, and_iff_left ((len H).rk_monic hi.monic)]

end OAI.NumberTheory.Langlands.Law.Ink

namespace OAI.NumberTheory.Langlands.Law.Ink
open scoped Ac

variable {H : Ac.{0}} {Z Z' : H}

@[expose] def row (b e : Mor Z Z) := b ≫ₐ e + (aid _ - e)

/-- Equation-only certificate, functorial without exactness assumptions. -/
@[expose] def Pass (b e : Mor Z Z) : Prop :=
  ∃ hi : (row b e).IsIso, (aid _ - e) ≫ₐ hi.iso.inv ≫ₐ b = 0

variable {b e : Mor Z Z} {b' e' : Mor Z' Z'} {f : Mor Z Z'}

theorem Pass.map {H' : Ac.{0}} (p : Pass b e) (F : AF H H') : Pass (F.map b) (F.map e) := by
  obtain ⟨hi, hz⟩ := p
  unfold Pass
  have h : row (F.map b) (F.map e) = F.map (row b e) := by simp [row]
  rw [h]
  refine ⟨F.map_isIso hi, ?_⟩
  have hinv : (F.map_isIso hi).iso.inv = F.map hi.iso.inv := by
    apply (F.map_isIso hi).cancel_left.mp
    rw [← F.map_seq, show row b e ≫ₐ _ = aid _ from hi.iso.hom_inv, F.map_aid]
    exact (F.map_isIso hi).iso.hom_inv
  rw [hinv, ← F.map_aid, ← F.map_sub, ← F.map_seq, ← F.map_seq, hz, F.map_zero]

theorem Pass.reflect {H' : Ac.{0}} (F : AF H H') (hf : F.Faithful)
    (hr : ∀ ⦃U V⦄ (m : Mor U V), (F.map m).IsIso → m.IsIso)
    (p : Pass (F.map b) (F.map e)) : Pass b e := by
  unfold Pass at p
  have h : row (F.map b) (F.map e) = F.map (row b e) := by simp [row]
  rw [h] at p
  obtain ⟨u,hz⟩ := p
  have hi := hr _ u
  have hinv : u.iso.inv = F.map hi.iso.inv := by
    apply u.cancel_left.mp
    rw [← F.map_seq, show row b e ≫ₐ _ = aid _ from hi.iso.hom_inv, F.map_aid]
    exact u.iso.hom_inv
  refine ⟨hi, hf ?_⟩
  rw [F.map_zero, F.map_seq, F.map_seq, F.map_sub, F.map_aid, ← hinv, hz]

theorem comm_row (hb : b ≫ₐ f = f ≫ₐ b') (he : e ≫ₐ f = f ≫ₐ e') :
    row b e ≫ₐ f = f ≫ₐ row b' e' := by
  unfold row
  rw [Mor.add_seq, Mor.seq_add, Mor.sub_seq, Mor.seq_sub, Mor.aid_seq, Mor.seq_aid,
    Mor.seq_assoc, he, ← Mor.seq_assoc, hb, Mor.seq_assoc]

private theorem commute (hb : b ≫ₐ f = f ≫ₐ b') (he : e ≫ₐ f = f ≫ₐ e')
    (u : (row b e).IsIso) (w : (row b' e').IsIso) :
    ((aid _ - e) ≫ₐ u.iso.inv ≫ₐ b) ≫ₐ f = f ≫ₐ (aid _ - e') ≫ₐ w.iso.inv ≫ₐ b' := by
  have h : u.iso.inv ≫ₐ f = f ≫ₐ w.iso.inv := by
    apply u.iso.hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq, ← Mor.seq_assoc, Mor.IsIso.iso_hom, comm_row hb he, Mor.seq_assoc,
      show row b' e' ≫ₐ _ = aid _ from w.iso.hom_inv, Mor.seq_aid]
  rw [Mor.seq_assoc, Mor.seq_assoc, hb, ← Mor.seq_assoc u.iso.inv, h, Mor.seq_assoc,
    ← Mor.seq_assoc, Mor.sub_seq, Mor.aid_seq, he, ← Mor.seq_assoc f (_ - _),
    Mor.seq_sub, Mor.seq_aid]

variable [Abel H] [Measured H]

theorem Pass.mono (p : Pass b' e') (hf : f.Monic)
    (hb : b ≫ₐ f = f ≫ₐ b') (he : e ≫ₐ f = f ≫ₐ e') : Pass b e := by
  obtain ⟨w,hz⟩ := p
  have hm := hf.seq w.monic
  rw [← comm_row hb he] at hm
  have hr := (len H).rk_monic (Mor.Monic.of_seq hm)
  have u := (len_faithful H).isIso_iff.mpr ⟨hr,hr⟩
  refine ⟨u, hf.cancel.mp ?_⟩
  rw [commute hb he u w, hz, Mor.seq_zero, Mor.zero_seq]

theorem Pass.epi (p : Pass b e) (hf : f.Epic)
    (hb : b ≫ₐ f = f ≫ₐ b') (he : e ≫ₐ f = f ≫ₐ e') : Pass b' e' := by
  obtain ⟨u,hz⟩ := p
  have hm := u.epic.seq hf
  rw [comm_row hb he] at hm
  have hr := (len H).rk_epic (Mor.Epic.of_seq hm)
  have w := (len_faithful H).isIso_iff.mpr ⟨hr,hr⟩
  refine ⟨w, hf.cancel.mp ?_⟩
  rw [← commute hb he u w, hz, Mor.seq_zero, Mor.zero_seq]

variable {A C : Ac.{0}} {X : C} {Y : A} {ι : Type} [Fintype ι]
  {k : Ink ι Y} {S : BiAF C A H} {x : ι → Mor X X}

theorem holds_iff_pass : k.Holds S x ↔ Pass (k.B S x) (k.E S X) := by
  rw [Pass, row, ← D_eq]
  exact ⟨fun h => ⟨h.isIso, (holds_iff_of_iso _).mp h⟩,
    fun ⟨hi,hz⟩ => (holds_iff_of_iso hi).mpr hz⟩

alias ⟨Holds.pass, Pass.holds⟩ := holds_iff_pass

end OAI.NumberTheory.Langlands.Law.Ink
