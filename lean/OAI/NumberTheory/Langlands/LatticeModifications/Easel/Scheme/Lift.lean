module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Setup.Inventory
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Voice
public import OAI.NumberTheory.Langlands.DustStack

/-!
# Lifting past a fee

Square as in `Supply.Vacuum.Carry`, without slot-separation hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

variable {N : Ac.{0}} [Tensor N] {r : RateCard} {c : Cost N} {w : Weave N Badge}
  {vol : (Col → ℝ) → ℝ} {j : Job}

open scoped Ac
open Insert

namespace Setup

variable (h : S.Setup d T r c w j)
include h

lemma compat {a b q : Cell Badge} (k : Join a b q) (m : q.Fits T.badges) :
    w.mult a b q ≫ₐ w.retain q = w.retain a ⊗ₐ w.retain b ≫ₐ w.mul a b q := by
  rw [Weave.retain,h.installation.valid.compat k m,Bits.top_res k.2.left,Bits.top_res k.2.right]
  rfl

lemma lift (k : CatWords A B C) (s : C ⊆ T.kit.tokens)
    (v : Spigot ((S.book d w).v B)) :
    ∃ u : Mor (w.term (S.base d A) (S.dust d A) ⊗ₒ v.carrier)
        (w.term (S.base d C) (S.dust d C) ⊗ₒ v.carrier),
      (w.retain (S.cell d A) ▷ₐ _ ≫ₐ u =
        one ((S.book d w).mul A B C) v.val ≫ₐ w.retain (S.cell d C) ▷ₐ _) ∧
      c.loss u = c.loss (w.gate (S.base d A) (S.cell d B) v) := by
  refine ⟨one (w.mul (S.cell d A) (S.cell d B) (S.cell d C))
    (v.val ≫ₐ w.retain (S.cell d B) ▷ₐ _), ?_, ?_⟩
  · change _ = one (w.mult ..) _ ≫ₐ _
    erw [one_post,h.compat (S.join d k) (h.legible.fits s),one_left,one_push,←Mor.seq_assoc,
        wl_seq_wr]
    rfl
  · let z := h.installation.valid.rotor.strong.mul_iso (S.dust_cat d k) (h.legible.dust s)
    refine (loss_speaker h.installation.workshop.toMeter
      (h.installation.light _ (h.legible.dust (k.left.trans s)))
      (w.b.mul (S.base d A) (S.base d B) (S.base d C)) z.iso v.val (w.retain (S.cell d B))).trans ?_
    rw [← (S.base_cat d k).eq]
    rfl

lemma retain_iso {a : Cell Badge} (m : a.Fits T.badges) (e : a.G = ∅) : (w.retain a).IsIso := by
  cases a; cases e
  have : Subsingleton (Bits (∅ : Finset Badges)) :=
    ⟨fun x y => Subtype.ext ((subset_empty.mp x.sub).trans (subset_empty.mp y.sub).symm)⟩
  apply Mor.IsIso.seq
  · exact ⟨w.retract _, h.installation.valid.split m, h.installation.valid.plain m.sub⟩
  · exact (bipro.singleton _ (Bits.top ∅)).hom_isIso

lemma meter : c.Meter := h.installation.workshop.toMeter

lemma plain_retain (s : A ⊆ T.kit.tokens) (p : A.Plain) :
    c.cost (w.retain (S.cell d A)) = c.rank ((S.book d w).v A) := by
  obtain ⟨_,x,-⟩ := h.retain_iso (h.legible.fits s) (dust_empty_iff.mpr p)
  exact h.meter.split_mono x

end Setup

lemma Session.pay (h : S.Session d T r c w vol j)
    (a : TestWord S.face T.kit j.R' A m) (t : TestWord S.face T.kit j.R' C m)
    (k : CatWords A B C) (b : B.Nonempty) (p : Blank B) (q : S.Coat B) :
    (c.cost (w.retain (S.cell d A)) - g j * (S.scale d r).unit m ≤
      c.cost (w.retain (S.cell d C))) ∧
    High c ((S.book d w).mul A B C)
      (g j * (S.scale d r).unit m + c.loss (w.retain (S.cell d A))) := by
  obtain ⟨v,rv⟩ := h.installation.workshop.supply ((S.book d w).v B)
  have before : T.kit.Before B m.word := t.marked.before.mono
    (fun _ z => mem_sdiff.mpr ⟨k.right z, fun e => disjoint_right.mp k.disj z (a.marked.subset e)⟩)
    Subset.rfl
  obtain ⟨u,s,e⟩ := h.toSetup.lift k t.valid v
  have bound := (h.pair a.valid (k.right.trans t.valid)).gate (test_nonempty a) b q p k.disj
    (mark_lags d a.marked a.slots before) v rv
  rw [← e,h.toSetup.unit a] at bound
  have mtr := h.toSetup.meter
  constructor
  · have z := mtr.cost_seq (w.retain (S.cell d A) ▷ₐ _) u
    rw [s,mtr.cost_wr,rv.rank,mul_one] at z
    have y := z.trans (mtr.cost_seq_r _ _)
    erw [mtr.cost_wr,rv.rank,mul_one] at y
    exact (sub_le_sub_left bound _).trans y
  · refine ⟨v,rv.rank, (mtr.loss_square s).trans (add_le_add bound ?_)⟩
    rw [mtr.loss_wr,rv.rank,mul_one]

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
