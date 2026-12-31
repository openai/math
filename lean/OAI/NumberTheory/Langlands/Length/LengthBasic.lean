module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Rank-nullity and modularity for abstract lengths

All identities (except faithfulness lemmas) work even without cancellation.
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open scoped Ac

universe v
variable {C : Ac} [Abel C] {G : Type v} [AddCommMonoid G] [PartialOrder G]
variable (ℓ : Length C G) {X Y Z : C}

theorem iso (e : IsoA X Y) : ℓ X = ℓ Y := by
  have : ShortExactA e.hom (0 : Mor Y 0) := {
    monic := e.hom_monic
    epic := fun _ => ⟨0, Subsingleton.elim ..⟩
    exact := ExactA.iff_range.mpr (by rw [e.hom_epic.range, Mor.ker_zero])
  }
  simpa using (ℓ.add this).symm

theorem isIso {f : Mor X Y} (hf : f.IsIso) : ℓ X = ℓ Y :=
  ℓ.iso hf.iso

theorem isZero (h : IsZeroA X) : ℓ X = 0 :=
  (ℓ.iso h.isoZero).trans ℓ.zero

theorem sb_add_quot (S : Sb X) : ℓ.sb S + ℓ S.quot = ℓ X :=
  (ℓ.add S.short).symm

theorem ker_add_rk (f : Mor X Y) : ℓ.sb f.ker + ℓ.rk f = ℓ X :=
  (ℓ.add f.short_factor).symm

theorem rk_add {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) : ℓ.rk f + ℓ.rk g = ℓ Y := by
  rw [rk, h.range, ker_add_rk]

@[simp] theorem sb_top (X : C) : ℓ.sb (⊤ : Sb X) = ℓ X :=
  ℓ.isIso ((Sb.incl_monic _).isIso (Mor.epic_iff_range.mpr (Sb.range_incl _)))

@[simp] theorem sb_bot (X : C) : ℓ.sb (⊥ : Sb X) = 0 :=
  ℓ.isZero (IsZeroA.iff_elements.mpr fun x =>
    (Sb.incl_monic _).eq_zero.mp ((⊥ : Sb X).incl_mem x))

@[simp] theorem rk_zero (X Y : C) : ℓ.rk (0 : Mor X Y) = 0 := by
  rw [rk, Mor.range_zero, sb_bot]

@[simp] theorem rk_neg (f : Mor X Y) : ℓ.rk (-f) = ℓ.rk f := by
  rw [rk, Mor.range_neg, ← rk]

@[simp] theorem rk_aid (X : C) : ℓ.rk (aid X) = ℓ X := by
  rw [rk, Mor.range_aid, sb_top]

theorem rk_monic {f : Mor X Y} (hf : f.Monic) : ℓ.rk f = ℓ X := by
  simpa only [hf.ker, sb_bot, zero_add] using ℓ.ker_add_rk f

theorem rk_epic {f : Mor X Y} (hf : f.Epic) : ℓ.rk f = ℓ Y := by
  rw [rk, hf.range, sb_top]

@[simp] theorem rk_incl (S : Sb X) : ℓ.rk S.incl = ℓ.sb S :=
  ℓ.rk_monic S.incl_monic

@[simp] theorem rk_proj (S : Sb X) : ℓ.rk S.proj = ℓ S.quot :=
  ℓ.rk_epic S.proj_epic

theorem rk_incl_seq (S : Sb X) (f : Mor X Y) : ℓ.rk (S.incl ≫ₐ f) = ℓ.sb (f.push S) := by
  rw [rk, Mor.range_seq, Sb.range_incl]

theorem sb_push_monic {f : Mor X Y} (hf : f.Monic) (S : Sb X) :
    ℓ.sb (f.push S) = ℓ.sb S :=
  (ℓ.rk_incl_seq S f).symm.trans (ℓ.rk_monic (S.incl_monic.seq hf))

theorem sb_push_add (f : Mor X Y) (S : Sb X) :
    ℓ.sb (f.push S) + ℓ.sb (S ⊓ f.ker) = ℓ.sb S := by
  have h := ℓ.ker_add_rk (S.incl ≫ₐ f)
  rw [rk_incl_seq, ← sb_push_monic _ S.incl_monic, Mor.ker_seq, Mor.push_pull, Sb.range_incl] at h
  rw [add_comm, inf_comm]; exact h

theorem sb_pull (f : Mor X Y) (T : Sb Y) :
    ℓ.sb (f.pull T) = ℓ.sb (T ⊓ f.range) + ℓ.sb f.ker := by
  rw [← sb_push_add _ f (f.pull T), Mor.push_pull, inf_eq_right.mpr (f.ker_le_pull T)]

theorem modular (S T : Sb X) : ℓ.sb (S ⊔ T) + ℓ.sb (S ⊓ T) = ℓ.sb S + ℓ.sb T := by
  -- (S+T)/S = T/(S∩T)
  have h := ℓ.sb_pull S.proj (S.proj.push T)
  rw [Mor.pull_push, S.proj_epic.range, inf_top_eq, Sb.ker_proj] at h
  rw [sup_comm, h, add_comm _ (ℓ.sb S), add_assoc, inf_comm]
  have h' := ℓ.sb_push_add S.proj T
  rw [Sb.ker_proj] at h'; rw [h']

@[simp] theorem bip (X Y : C) : ℓ (bip X Y) = ℓ X + ℓ Y :=
  ℓ.add (bip.short_inl X Y)

open bip

private theorem range_map {W : C} (f : Mor X Y) (g : Mor Z W) :
    (map f g).range = f.range.prod g.range := by
  apply Sb.ext
  intro p
  constructor
  · rintro ⟨q, rfl⟩; simp [Mor.mem_range]
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨pair x y, by simp [hx,hy]⟩

@[simp] theorem sb_prod (S : Sb X) (T : Sb Y) : ℓ.sb (S.prod T) = ℓ.sb S + ℓ.sb T := by
  have him : (map S.incl T.incl).range = S.prod T := by
    rw [range_map, S.range_incl, T.range_incl]
  have hm : (map S.incl T.incl).Monic := by
    intro x y h
    rw [map_apply, map_apply, pair_inj] at h
    exact el_ext (S.incl_monic h.1) (T.incl_monic h.2)
  rw [← him, ← rk, ℓ.rk_monic hm, bip]
  rfl

@[simp] theorem rk_map {W : C} (f : Mor X Y) (g : Mor Z W) :
    ℓ.rk (map f g) = ℓ.rk f + ℓ.rk g := by
  rw [rk, range_map, sb_prod, ← rk, ← rk]


theorem rk_eq_quot_ker (f : Mor X Y) : ℓ.rk f = ℓ f.ker.quot :=
  (ℓ.iso f.quotKerIsoRange).symm

theorem rk_seq_add (f : Mor X Y) (g : Mor Y Z) :
    ℓ.rk (f ≫ₐ g) + ℓ.sb (f.range ⊓ g.ker) = ℓ.rk f := by
  rw [rk, Mor.range_seq, sb_push_add, ← rk]

theorem rk_seq_monic (f : Mor X Y) {g : Mor Y Z} (hg : g.Monic) :
    ℓ.rk (f ≫ₐ g) = ℓ.rk f := by
  rw [rk, Mor.range_seq, ℓ.sb_push_monic hg, ← rk]

theorem rk_epic_seq {f : Mor X Y} (hf : f.Epic) (g : Mor Y Z) :
    ℓ.rk (f ≫ₐ g) = ℓ.rk g := by
  rw [rk, hf.range_seq, ← rk]

section Order

variable [IsOrderedAddMonoid G]

theorem sb_le (S : Sb X) : ℓ.sb S ≤ ℓ X :=
  (le_add_of_nonneg_right (ℓ.nonneg _)).trans_eq (ℓ.sb_add_quot S)

theorem rk_le_src (f : Mor X Y) : ℓ.rk f ≤ ℓ X :=
  (le_add_of_nonneg_left (ℓ.sb_nonneg _)).trans_eq (ℓ.ker_add_rk f)

theorem rk_le_tgt (f : Mor X Y) : ℓ.rk f ≤ ℓ Y :=
  ℓ.sb_le f.range

theorem monic_le {f : Mor X Y} (hf : f.Monic) : ℓ X ≤ ℓ Y :=
  (ℓ.rk_monic hf).symm.trans_le (ℓ.rk_le_tgt f)

theorem epic_le {f : Mor X Y} (hf : f.Epic) : ℓ Y ≤ ℓ X :=
  (ℓ.rk_epic hf).symm.trans_le (ℓ.rk_le_src f)

theorem sb_mono : Monotone (ℓ.sb (X := X)) :=
  fun _ _ h => ℓ.monic_le (Sb.ofLE_monic h)

theorem quot_anti {S T : Sb X} (h : S ≤ T) : ℓ T.quot ≤ ℓ S.quot :=
  ℓ.epic_le (Sb.quotOfLE_epic h)

theorem sb_push_le (f : Mor X Y) (S : Sb X) : ℓ.sb (f.push S) ≤ ℓ.sb S :=
  (le_add_of_nonneg_right (ℓ.sb_nonneg _)).trans_eq (ℓ.sb_push_add f S)

theorem rk_le_of_range_le {f : Mor X Z} {g : Mor Y Z} (h : f.range ≤ g.range) :
    ℓ.rk f ≤ ℓ.rk g :=
  ℓ.sb_mono h

theorem rk_le_of_ker_le {f : Mor X Y} {g : Mor X Z} (h : g.ker ≤ f.ker) :
    ℓ.rk f ≤ ℓ.rk g := by
  rw [rk_eq_quot_ker, rk_eq_quot_ker]
  exact ℓ.quot_anti h

theorem rk_seq_le_left (f : Mor X Y) (g : Mor Y Z) : ℓ.rk (f ≫ₐ g) ≤ ℓ.rk f :=
  ℓ.rk_le_of_ker_le (f.ker_le_seq g)

theorem rk_seq_le_right (f : Mor X Y) (g : Mor Y Z) : ℓ.rk (f ≫ₐ g) ≤ ℓ.rk g :=
  ℓ.rk_le_of_range_le (f.range_seq_le g)

theorem sb_sup_le (S T : Sb X) : ℓ.sb (S ⊔ T) ≤ ℓ.sb S + ℓ.sb T :=
  (le_add_of_nonneg_right (ℓ.sb_nonneg _)).trans_eq (ℓ.modular S T)

theorem rk_add_le (f g : Mor X Y) : ℓ.rk (f + g) ≤ ℓ.rk f + ℓ.rk g := by
  apply le_trans _ (ℓ.sb_sup_le f.range g.range)
  apply ℓ.sb_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨_, ⟨x,rfl⟩, _, ⟨x,rfl⟩, (Mor.add_apply ..).symm⟩

theorem rk_sub_le (f g : Mor X Y) : ℓ.rk (f - g) ≤ ℓ.rk f + ℓ.rk g := by
  simpa only [sub_eq_add_neg, rk_neg] using ℓ.rk_add_le f (-g)

/-- Sylvester's inequality. -/
theorem le_rk_seq_add (f : Mor X Y) (g : Mor Y Z) :
    ℓ.rk f + ℓ.rk g ≤ ℓ.rk (f ≫ₐ g) + ℓ Y := by
  rw [← ℓ.rk_seq_add f g, ← ℓ.ker_add_rk g, ← add_assoc]
  exact add_le_add_left (add_le_add_right (ℓ.sb_mono inf_le_right) _) _

theorem rk_add_le_of_seq_zero {f : Mor X Y} {g : Mor Y Z} (h : f ≫ₐ g = 0) :
    ℓ.rk f + ℓ.rk g ≤ ℓ Y := by
  simpa only [h, rk_zero, zero_add] using ℓ.le_rk_seq_add f g

end Order

namespace Faithful

variable {ℓ} (hf : ℓ.Faithful)
include hf

theorem eq_zero : ℓ X = 0 ↔ IsZeroA X :=
  ⟨hf X, ℓ.isZero⟩

theorem sb_eq_zero {S : Sb X} : ℓ.sb S = 0 ↔ S = ⊥ := by
  constructor
  · intro h
    have : IsZeroA S.obj := hf _ h
    rw [← S.range_incl, this.eq_from S.incl, Mor.range_zero]
  · rintro rfl; simp

theorem rk_eq_zero {f : Mor X Y} : ℓ.rk f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have : f.range ≤ ⊥ := le_of_eq (hf.sb_eq_zero.mp h)
    exact Mor.ext fun x => by rw [Mor.zero_apply]; exact this ⟨x,rfl⟩
  · rintro rfl; simp

variable [IsCancelAdd G]

theorem sb_eq {S T : Sb X} (h : S ≤ T) (he : ℓ.sb S = ℓ.sb T) : S = T := by
  have hp := ℓ.sb_push_add S.proj T
  rw [Sb.ker_proj, inf_eq_right.mpr h, he] at hp
  have : S.proj.push T = ⊥ :=
    hf.sb_eq_zero.mp (add_right_cancel (hp.trans (zero_add _).symm))
  refine le_antisymm h ?_
  simpa only [Mor.pull_bot, Sb.ker_proj] using Mor.push_le_iff.mp this.le

theorem sb_strictMono [IsOrderedAddMonoid G] (X : C) : StrictMono (ℓ.sb (X := X)) :=
  fun _ _ h => lt_of_le_of_ne (ℓ.sb_mono h.le) (fun e => h.ne (hf.sb_eq h.le e))

theorem monic_of_rk {f : Mor X Y} (h : ℓ.rk f = ℓ X) : f.Monic := by
  rw [Mor.monic_iff_ker, ← hf.sb_eq_zero]
  exact add_right_cancel (((ℓ.ker_add_rk f).trans h.symm).trans (zero_add _).symm)

theorem epic_of_rk {f : Mor X Y} (h : ℓ.rk f = ℓ Y) : f.Epic :=
  Mor.epic_iff_range.mpr (hf.sb_eq le_top (h.trans (ℓ.sb_top Y).symm))

theorem monic_iff {f : Mor X Y} : f.Monic ↔ ℓ.rk f = ℓ X :=
  ⟨ℓ.rk_monic, hf.monic_of_rk⟩

theorem epic_iff {f : Mor X Y} : f.Epic ↔ ℓ.rk f = ℓ Y :=
  ⟨ℓ.rk_epic, hf.epic_of_rk⟩

theorem isIso_iff {f : Mor X Y} : f.IsIso ↔ ℓ.rk f = ℓ X ∧ ℓ.rk f = ℓ Y := by
  rw [Mor.isIso_iff, hf.monic_iff, hf.epic_iff]

theorem exact_of_rk_add {f : Mor X Y} {g : Mor Y Z} (hz : f ≫ₐ g = 0)
    (h : ℓ.rk f + ℓ.rk g = ℓ Y) : ExactA f g :=
  ExactA.iff_range.mpr (hf.sb_eq (Mor.range_le_ker_iff.mpr hz)
    (add_right_cancel (h.trans (ℓ.ker_add_rk g).symm)))

theorem exact_iff {f : Mor X Y} {g : Mor Y Z} :
    ExactA f g ↔ f ≫ₐ g = 0 ∧ ℓ.rk f + ℓ.rk g = ℓ Y :=
  ⟨fun h => ⟨h.seq_eq_zero, ℓ.rk_add h⟩, fun h => hf.exact_of_rk_add h.1 h.2⟩

end Faithful
end OAI.NumberTheory.Langlands.Length
