module

public import OAI.NumberTheory.Langlands.ProtoAdd.Bundle
public import OAI.NumberTheory.Langlands.ExReg
public import OAI.NumberTheory.Langlands.Ac.Size
import OAI.NumberTheory.Langlands.ResolveSize
import OAI.NumberTheory.Langlands.AF.Resolves.IsKer

/-!
# Exact completion input from a saturated system

Paper 1, abelian envelope. Here we use exact completion with the coverage by strict
epimorphisms; this recovers bundles fully faithfully and sends strict short exact
sequences to short exact sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ProtoAdd

open scoped Ac

variable {G : Ac} [Abel G] {P : ProtoAdd G} {x y z : P.B} {f : Mor x y} {g : Mor y z}

theorem SE.of_seq (h : P.SE (f ≫ₐ g)) : P.SE g := by
  have k := h.epic
  rw [AF.map_seq] at k
  have b := (P.intg f).pull (P.gen.map g).ker
  rw [← Mor.pull_push, ← Mor.range_seq, k.range, Mor.pull_top, ← Mor.ker_seq,
    ← AF.map_seq, ← coe_weight, h.total, add_right_comm,
    (P.cancellable _ (P.intg _).endpoints.2).add_le_add_iff_right, ← coe_weight] at b
  exact P.se_of_le g k.of_seq b

theorem isMono (h : (P.gen.map f).Monic) : f.IsMono :=
  fun _ _ h0 => P.ext (h.cancel.mp (by rw [← AF.map_seq, h0]; simp))

theorem Saturated.isMono_iff (h : P.Saturated) : f.IsMono ↔ (P.gen.map f).Monic :=
  ⟨fun k => h.gen_monic _ fun _ he => k he, isMono⟩

theorem SM.isKer (h : P.SM f) (k : ExactA (P.gen.map f) (P.gen.map g)) :
    IsKer f g where
  mono := isMono h.monic
  zero := P.ext k.seq_eq_zero
  lift _ p hp := h.lift p (by
    rw [k.range, Mor.range_le_ker_iff, ← AF.map_seq, hp, AF.map_zero])

theorem Saturated.isKer_iff (h : P.Saturated) :
    IsKer f g ↔ P.SM f ∧ ExactA (P.gen.map f) (P.gen.map g) := by
  refine ⟨fun k => ?_, fun hk => hk.1.isKer hk.2⟩
  obtain ⟨w, i, hi, he⟩ := h.kernel g
  obtain ⟨j, hj⟩ := k.lift i (P.ext he.seq_eq_zero)
  have hf := h.isMono_iff.mp k.mono
  have hr : (P.gen.map f).range = (P.gen.map g).ker := by
    refine le_antisymm ?_ ?_
    · rw [Mor.range_le_ker_iff, ← AF.map_seq, k.zero, AF.map_zero]
    · rw [← he.range, ← hj, AF.map_seq]
      exact Mor.range_seq_le ..
  refine ⟨P.range_sm _ hf ?_, ExactA.iff_range.mpr hr⟩
  have hm := hi.monic
  rw [← hj, AF.map_seq] at hm
  have hj' : (P.gen.map j).range = ⊤ := by
    rw [← hf.push_injective.eq_iff, ← Mor.range_seq, Mor.push_top,
      ← AF.map_seq, hj, hr, he.range]
  have hb := (P.intg j).total_le_range hm.of_seq
  rw [hr, ← he.range, hi.range, coe_weight, coe_weight, ← hj']
  exact hb

/-- Coverage on symbols by strict epimorphisms. -/
def Saturated.covers (h : P.Saturated) : Covers P.B where
  cov := P.SE
  id := P.se_aid
  seq := SE.seq
  cancel := SE.of_seq
  base k g := by
    obtain ⟨w, i, p, hp, he⟩ := h.base k g
    exact ⟨w, p, i, hp, he⟩

theorem Saturated.regular (h : P.Saturated) : h.covers.Regular where
  ker f := by
    obtain ⟨z, i, hi, he⟩ := h.kernel f
    exact ⟨z, i, hi.isKer he⟩
  factor f := by
    obtain ⟨z, p, i, hp, hi, he⟩ := h.factor f
    exact ⟨z, p, i, he, hp, isMono hi⟩
  iso := fun {x y f} (k : P.SE f) l =>
    P.isIso f (Mor.isIso_iff.mpr ⟨h.isMono_iff.mp l, k.epic⟩) k.strict

variable {C : Ac} [Abel C]

/-- The functor exhibits exact completion. -/
structure Resolution (P : ProtoAdd G) (i : AF P.B C) : Prop where
  saturated : P.Saturated
  resolves : i.Resolves
  epic {x y : P.B} (f : Mor x y) : (i.map f).Epic ↔ P.SE f

namespace Resolution

variable {i : AF P.B C} (h : P.Resolution i)
include h

theorem monic : (i.map f).Monic ↔ (P.gen.map f).Monic := by
  rw [← h.resolves.isMono_iff, Saturated.isMono_iff h.saturated]

theorem ker :
    (i.map f).Monic ∧ ExactA (i.map f) (i.map g) ↔
      P.SM f ∧ ExactA (P.gen.map f) (P.gen.map g) := by
  rw [← h.resolves.isKer_iff, Saturated.isKer_iff h.saturated]

theorem ses : ShortExactA (i.map f) (i.map g) ↔ P.SES f g := by
  constructor
  · rintro ⟨m, e, p⟩
    obtain ⟨m', e'⟩ := h.ker.mp ⟨m, e⟩
    exact ⟨m', (h.epic _).mp p, e'⟩
  · rintro ⟨m, p, e⟩
    obtain ⟨m', e'⟩ := h.ker.mpr ⟨m, e⟩
    exact ⟨m', e', (h.epic _).mpr p⟩

theorem relExact : i.RelExact P.gen where
  mono _ _ _ := h.monic.mp
  rightExact := by
    intro _ _ _ _ _ k
    have w := (h.ses.mp k).short
    exact ⟨w.exact, w.epic⟩

theorem relAdditive : i.RelAdditive P.weight := by
  intro _ _ _ _ _ k
  exact (h.ses.mp k).weight

end Resolution

end OAI.NumberTheory.Langlands.ProtoAdd

namespace OAI.NumberTheory.Langlands

open Cardinal

variable {κ : Cardinal.{0}} {G : Ac.{0}} [Abel G]

namespace Ac.SizeLE

theorem sb (h : G.SizeLE κ) (hκ : ℵ₀ ≤ κ) (X : G) :
    #(Sb X) ≤ κ := by
  let r (a : Σ Y, Mor Y X) := a.2.range
  have hr : Function.Surjective r := fun U => ⟨⟨_, U.incl⟩, U.range_incl⟩
  exact (mk_le_of_surjective hr).trans (Ac.mk_sigma_le hκ h.obj fun _ => h.mor ..)

theorem sq (h : G.SizeLE κ) (hκ : ℵ₀ ≤ κ) (X Y : G) :
    #(Sq X Y) ≤ κ := by
  have hi : Function.Injective (fun q : Sq X Y => q.rel) := by
    rintro ⟨⟩ ⟨⟩ rfl
    rfl
  exact (mk_le_of_injective hi).trans (h.sb hκ _)

end Ac.SizeLE

namespace ProtoAdd

variable (P : ProtoAdd G)

theorem seg_size (hκ : ℵ₀ ≤ κ) (h : G.SizeLE κ)
    (hs : ∀ X, #(P.Sym X) ≤ κ) (Y : G) :
    #(P.Seg Y) ≤ κ := by
  let f (s : P.Seg Y) : Σ X, Σ _ : P.Sym X, Sq X Y := ⟨_, s.sym, s.q⟩
  have hi : Function.Injective f := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl
  exact (mk_le_of_injective hi).trans (Ac.mk_sigma_le hκ h.obj fun _ =>
    Ac.mk_sigma_le hκ (hs _) fun _ => h.sq hκ ..)

theorem size (hκ : ℵ₀ ≤ κ) (h : G.SizeLE κ) (hs : ∀ X, #(P.Sym X) ≤ κ) :
    P.B.SizeLE κ where
  obj := Ac.mk_sigma_le hκ h.obj hs
  mor x y := by
    have hi : Function.Injective (fun f : Mor x y => P.gen.map f) := fun _ _ => P.ext
    exact (mk_le_of_injective hi).trans (h.mor ..)

theorem Saturated.resolution [ExRegAPI] {P : ProtoAdd G} (h : P.Saturated) :
    ∃ (C : Ac.{0}) (_ : Abel C) (i : AF P.B C), P.Resolution i ∧
      ∀ κ, ℵ₀ ≤ κ → G.SizeLE κ → (∀ X, #(P.Sym X) ≤ κ) → C.SizeLE κ := by
  obtain ⟨C, _, i, hi, he, ks⟩ := h.regular.exists_completion
  exact ⟨C, inferInstance, i, ⟨h, hi, he⟩, fun κ hκ hg hs => ks κ hκ (P.size hκ hg hs)⟩

end ProtoAdd
end OAI.NumberTheory.Langlands
