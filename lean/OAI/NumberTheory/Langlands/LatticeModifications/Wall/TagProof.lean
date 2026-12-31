module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar

/-! # Ordinary reading as a special case of adjusted reading -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape Hasse

public theorem tagAPI (R : Roster) [ShopAPI R] : TagAPI R where
  tag S i D b ℓ h a d n r := by
    let s : Shop (S.gd ℓ).refl i d 0 := ⟨fun _ => 1⟩
    obtain ⟨v, hv⟩ := ShopAPI.sell (D := D) (b := b) s r (by simpa using h)
    have cost : s.cost = 0 := Finset.sum_eq_zero fun _ _ => rfl
    have voucher {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ℓ A) (y : S.atlas ⊤ A) :
        s.voucher D x y = S.voucher i D d y :=
      (S.profile i).transcript_one ..
    have wallet {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ℓ A) (y : S.atlas ⊤ A) :
        s.wallet D r x y = S.wallet i D d r y :=
      congrArg (r.pair D) (voucher x y)
    exact ⟨v, {
      level := hv.level
      valid := hv.valid
      horiz := by rw [hv.horiz, EPicR.pull_id, cost, map_zero, sub_zero]
      narrow y j := by
        simpa [voucher] using hv.narrow ((S.forget le_top).app y) y rfl j
      margin y := by simpa only [wallet] using hv.margin ((S.forget le_top).app y) y rfl
      hasSig ha y := by simpa only [wallet] using hv.hasSig ha ((S.forget le_top).app y) y rfl
      price A _ _ y := by
        rw [← wallet ((S.forget le_top).app y)]
        exact hv.price A _ y rfl }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
