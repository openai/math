module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Companion
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Spectators and paper -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Cert

open CategoryTheory.Langlands

omit [R.Ambient] in
private lemma swap_gen (A B C : R.Bundle) :
    ((A.tensor B).tensor C).map ((A.tensor C).tensor B)
      (tSwapRight A.obj B.obj C.obj).hom =
      (tSwapRight A.gen B.gen C.gen).hom := by
  rw [tSwapRight_hom, Bundle.map_seq _ ((B.tensor A).tensor C),
    Bundle.map_seq _ (B.tensor (A.tensor C)), Bundle.map_tensor,
    Bundle.map_aid, Bundle.map_tAssoc_hom, Bundle.map_tBraid_hom]
  erw [B.map_tBraid_hom (A.tensor C)]
  rfl

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)
variable (D : R.N)
variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}

private lemma swap_sections (hw : 0 ≤ w) (x : X.Cut) (y)
    (h : (q.companion D).pre y = (tRight (R.ofN D).gen).sub (q.pre x)) :
    (((q.companion D).C.tensor (t.T w)).map
        ((q.C.tensor (t.T w)).tensor (R.ofN D))
        (tSwapRight q.C.obj (R.ofN D).obj (t.T w).obj).hom).push
      ((q.companion D).sec w y) =
      (tRight (R.ofN D).gen).sub (q.sec w x) := by
  let U := R.ofN D
  let e := tBraid q.C.gen U.gen
  have n : U.Neutral := D.2
  have a : (U.tensor q.C).Integral (q.companion D).C e.inv :=
    ⟨_, q.C.map_tBraid_inv U⟩
  have b : e.inv.pull ((q.companion D).pre y) = (tLeft U.gen).sub (q.pre x) := by
    rw [h, ← e.push_eq_pull, ← Sb.tensor_top, Sb.braid_push_tensor, Sb.top_tensor]
  have c : (e.hom ▷ₐ (t.T w).gen).push ((q.companion D).sec w y) =
      (tAssoc U.gen q.C.gen (t.T w).gen).hom.pull ((tLeft U.gen).sub (q.sec w x)) := by
    have z := k.sections.sections_pull hw ((q.companion D).core y) (n.tensor q.neutral) a
    rw [b,k.sections.sections_tLeft hw (q.core x) n] at z
    exact (((tRight (t.T w).gen).iso e).push_eq_pull _).trans z.symm
  erw [swap_gen q.C U, tSwapRight_hom, Mor.seq_push, Mor.seq_push, c,
    (tAssoc ..).hom_epic.push_pull, ← Sb.top_tensor, Sb.braid_push_tensor, Sb.tensor_top]

private lemma rows (hw : 0 ≤ w) :
    ∃ j, ((q.companion D).roll w).obj.IsoSquare
      ((q.roll w).right (R.ofN D)).obj
      (tSwapRight q.C.obj (R.ofN D).obj (t.T w).obj) j := by
  apply SSQ.exists_isoSquare
  · rw [SSQ.right_hi, roll_hi _ hw, roll_hi _ hw]
    exact q.swap_sections D hw _ _ (q.companion_hi D)
  · rw [SSQ.right_lo, roll_lo _ hw, roll_lo _ hw]
    exact q.swap_sections D hw _ _ (q.companion_lo D)

/-- Paper mover as total arrow for sequences. -/
def bookSwap (w) : Mor ((q.companion D).paper w).obj ((q.paper w).tensor (R.ofN D)).obj :=
  ((q.companion D).roll w).obj.send ((q.roll w).right (R.ofN D)).obj
    (tSwapRight q.C.obj (R.ofN D).obj (t.T w).obj).hom

lemma square_swap (hw : 0 ≤ w) :
    ((q.companion D).roll w).obj.Square ((q.roll w).right (R.ofN D)).obj
      (tSwapRight q.C.obj (R.ofN D).obj (t.T w).obj).hom (q.bookSwap D w) := by
  obtain ⟨_,j⟩ := q.rows D hw
  exact Sq.square_send j.hom.carries

lemma bookSwap_iso (hw : 0 ≤ w) : (q.bookSwap D w).IsIso := by
  obtain ⟨e,j⟩ := q.rows D hw
  rw [(q.square_swap D hw).uniq j.hom rfl]
  exact e.hom_isIso

lemma companion_ev (hw : 0 ≤ w) (hf : l.SlotOK w f) :
    (q.companion D).ev w f ≫ₐ (m.slotMover false l w f).app X.obj D =
      q.bookSwap D w ≫ₐ q.ev w f ▷ₐ (R.ofN D).obj :=
  (((q.companion D).square_ev hf hw).seq (q.companion_slit D hf)).uniq
    ((q.square_swap D hw).seq ((q.square_ev hf hw).right _)) (swap_post _)

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
