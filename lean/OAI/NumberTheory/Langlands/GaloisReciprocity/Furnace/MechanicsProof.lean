module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mechanics
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RadixOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-!
# Two-prime and radial laws from the tape
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B : R.Bundle}

private theorem exchange (f : Mor A.obj B.obj) (x : A.Cut) (y : B.Cut) :
    - A.d (x ⊓ (A.map B f).pull y) + - B.d ((A.map B f).push x ⊔ y) ≤ - A.d x + - B.d y := by
  have e : A.Integral B (A.map B f) := ⟨_,rfl⟩
  rw [add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← EReal.neg_add (.inr (A.d_ne_top _)) (.inl (B.d_ne_top _)),
    ← EReal.neg_add (.inr (B.d_ne_top _)) (.inl (A.d_ne_top _)),
    EReal.neg_le_neg_iff]
  exact e.exchange x y

private theorem cheap (f : Mor A.obj B.obj) (a : A.Neutral) (x : A.Cut) :
    - B.d ((A.map B f).push x) ≤ - A.d x := by
  have h := exchange f x ⊥
  rw [Bundle.d_bot,neg_zero,add_zero,sup_bot_eq] at h
  exact (le_add_of_nonneg_left (EReal.neg_nonneg.mpr (a.nonpos _))).trans h

private theorem transport {f : Mor A.obj B.obj} (split : ∃ g, f ≫ₐ g = aid _) :
    (A.map B f).Monic ∧
      (A.Neutral → B.Neutral → ∀ x, - B.d ((A.map B f).push x) = - A.d x) := by
  obtain ⟨g,e⟩ := split
  have ee : A.map B f ≫ₐ B.map A g = aid _ := by
    rw [Bundle.map_seq_map,e,Bundle.map_aid]
  refine ⟨Mor.Monic.of_seq (g := B.map A g) ?_, fun a b x => le_antisymm (cheap f a x) ?_⟩
  · rw [ee]
    exact (Mor.IsIso.aid _).monic
  · have h := cheap g b ((A.map B f).push x)
    rwa [← Mor.seq_push,ee,Mor.aid_push] at h

private theorem dual_push {f : Mor A.gen B.gen} (h : f.Monic) (x : A.Cut) :
    rk (toDual (f.push x)) = rk (toDual x) + B.rank - A.rank := by
  rw [rk_toDual,rk_toDual, Ranked.dualOffset_eq,Ranked.dualOffset_eq,
    Sb.rk_bot,Sb.rk_bot,Sb.rk_top,Sb.rk_top,Sb.rk_eq,Sb.rk_eq,
    (len R.G).sb_push_monic h]
  change 0 + B.rank - _ = 0 + A.rank - _ + _ - _
  abel

variable [R.NeutralTensor] {K : Sky} {k : Seat R K}

public theorem mechanics (hk : k.Valid) (hu : k.t.uses = Set.univ)
    (C : R.Bundle) (hc : C.Neutral) (hr : C.rank = 1) :
    Mechanics k C := by
  have valid : k.t.Valid := hk.phase.tape
  have u (p) : p ∈ k.t.uses := hu ▸ Set.mem_univ _
  have a {v} (hv : 0 < v) : (k.ET C v).Neutral := (valid.neutral hv.le).tensor hc
  have r {v} (hv : 0 < v) : (k.ET C v).rank = v := by
    have e : (k.ET C v).rank = (k.t.T v).rank * C.rank := R.rank_tensor ..
    rw [e,valid.rank hv.le,hk.mult,one_mul,hr,mul_one]
  have radix (p) {v w} (hv : 0 < v) (hw : v ≤ w) :
      (k.radixG C p v w).Monic ∧ (∀ x, k.ht C w (up k C p v w x) = k.ht C v x) := by
    obtain ⟨f,h⟩ := valid.radT_split (u p) hv.le hw
    let F := tRight C.obj
    have sp : ∃ g, k.radix C p v w ≫ₐ g = aid _ :=
      ⟨F.map f, (F.map_seq _ _).symm.trans ((congrArg F.map h).trans (F.map_aid _))⟩
    have t := transport (A := k.ET C v) (B := k.ET C w) sp
    rw [Seat.map_radix] at t
    exact ⟨t.1,fun x => t.2 (a hv) (a (hv.trans_le hw)) x.ofDual⟩
  constructor
  · exact fun p _ _ hv hw => (radix p hv hw).1
  · intro p v w hv hw x
    simpa only [up, toDual_ofDual,r hv,r (hv.trans_le hw)] using
      dual_push (A := k.ET C v) (B := k.ET C w) (radix p hv hw).1 x.ofDual
  · exact fun p _ _ hv hw => (radix p hv hw).2
  · exact fun hv x => EReal.neg_nonneg.mpr ((a hv).nonpos x.ofDual)
  · intro v hv
    rw [Seat.ht, ofDual_bot,Bundle.d_top,(a hv).deg,EReal.coe_zero,neg_zero]
  · intro v _ x y
    have h := exchange (aid _) x.ofDual y.ofDual
    rw [Bundle.map_aid, Mor.aid_pull, Mor.aid_push] at h
    exact h
  · intro p t v w ht hv hw x
    apply eq_of_forall_le_iff
    intro y
    rw [← rad_le,← rad_le,← rad_le,hk.rad_trans C (u p) ht.le hv hw]
  · intro p q s t v w hs ht hv hw x
    apply eq_of_forall_le_iff
    intro y
    rw [← rad_le,← rad_le,← rad_le,← rad_le,
      hk.rad_comm C (u q) (u p) hs.le hv ht (by linarith)]
  · intro p q hpq t v w ht hv hw
    have h := Bundle.map_isIso ((k.t.T v).bip (k.t.T t)) (k.t.T w)
      (valid.twoPrime (u p) (u q) hpq hv.le ht.le ((add_comm ..).trans hw))
    rw [Bundle.map_desc] at h
    let F := tRight C.gen
    have e := (F.bipIso _ _).inv_isIso.seq (F.map_isIso h)
    rw [F.bipIso_desc] at e
    apply ofDual.injective
    rw [ofDual_inf,ofDual_bot]
    unfold up
    rw [ofDual_toDual,ofDual_toDual,ofDual_bot,ofDual_bot,Mor.push_top,Mor.push_top,← bip.range_desc]
    exact e.epic.range

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
