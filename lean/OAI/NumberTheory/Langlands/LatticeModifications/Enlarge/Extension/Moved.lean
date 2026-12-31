module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.Step
public import OAI.NumberTheory.Langlands.StorageCountable

/-!
# Matches with fresh positions after extension

Pick an identification in the old system. Apply extension; then move the
whole placement into a designated bank, eventually avoiding any tiny region.
Thus obtain a family of matches supported accordingly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
open scoped Ac

structure Shifts (S : Store) (b : S.Region) where
  move : S.Region → S.Move
  bank (t) : S.act (move t) ⊤ ≤ b
  fresh (r) : S.Tiny r → ∀ᶠ t in S.tails, S.act (move t) ⊤ ≤ b \ r

theorem shifts_nonempty {S : Store} {b : S.Region} (hb : S.Bank b) :
    Nonempty (Shifts S b) := by
  have pick (t) : ∃ m : S.Move, S.act m ⊤ ≤ b ∧ (S.Tiny t → S.act m ⊤ ≤ b \ t) := by
    by_cases h : S.Tiny t
    · obtain ⟨m, hm⟩ := hb.sdiff h
      exact ⟨m, hm.trans sdiff_le, fun _ => hm⟩
    · obtain ⟨m, hm⟩ := hb
      exact ⟨m, hm, fun a => (h a).elim⟩
  choose m a c using pick
  exact ⟨⟨m, a, fun r h => ⟨r, h, fun t ht hrt =>
    (c t ht).trans (sdiff_le_sdiff_left hrt)⟩⟩⟩

variable {I : Type} {M : Ac} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
  [Serre.Available.{0}] {S : Store} {W : Stock M S} {U : UFrame I} {E : I → Extension W}
  {h : W.F.Scales 1}
  (s : Stock.Step U (fun _ => W) (fun _ => h))
  (t : Stock.Step U (fun i => (E i).V) (fun i => (E i).scale h))
  {X Y : (U.ranked (fun _ => M)).cat}
  {b : (U.store (fun i => (E i).T)).Region}
  (k : Shifts (U.store (fun i => (E i).T)) b)
  (e : IsoA (s.stock.F X) (s.stock.F Y))

local notation "T'" => U.store (fun i => T (E i))
local notation "Q" => U.ranked (fun _ => W.C)
local notation "R" => U.ranked (fun i => Stock.C (V (E i)))

def arc (p : (T').Region) : IsoA (t.stock.F X) (t.stock.F Y) :=
  t.stock.stored.moveIso (k.move p) ((ink U E).iso e)

theorem arc_banked (p : (T').Region) :
    t.stock.stored.Supports b (arc s t k e p).hom :=
  (t.stock.stored.supports_move _ _).mono (k.bank p)

theorem arc_fresh (r : (T').Region) (hr : (T').Tiny r) :
    ∀ᶠ p in (T').tails, t.stock.stored.Supports (b \ r) (arc s t k e p).hom :=
  (k.fresh r hr).mono fun _ h => (t.stock.stored.supports_move _ _).mono h

/-- Calculate the moved image (hence also arc hom or inv) using
representatives. -/
theorem move_ink_map (m : ∀ i, (E i).T.Move) (f : ∀ i, W.arr (X.rep i) (Y.rep i)) :
    t.stock.stored.move (U.cls m)
      ((ink U E).map ((Q).map (s.stock.F X) (s.stock.F Y) f)) =
    (R).map (t.stock.F X) (t.stock.F Y)
      (fun i => (E i).V.stored.move (m i) ((E i).push.map (f i))) := by
  rw [ink_map]
  exact t.move_map m X Y _

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
