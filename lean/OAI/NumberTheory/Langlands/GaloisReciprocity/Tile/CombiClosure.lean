module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.ExposureAPI

import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Frame.FrameProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.ExposureProof
import OAI.NumberTheory.Langlands.FinLaw.EntropyPi

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open FinLaw

local instance : HAPI where
  mono := by
    intro Ω α β p X Y h
    exact Refines.entropy_le fun x _ y _ => h x y
  pair := entropy_pair_le
  pi p X := p.entropy_joint_le X
  card {Ω α} p {X} s h {K} hK := by
    let Y (x : Ω) : s := ⟨X x,h x⟩
    have hs : 0 < (s.card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨_,h (Classical.choice p.nonempty)⟩
    calc
      p.entropy X ≤ p.entropy Y :=
        Refines.entropy_le fun _ _ _ _ h' => congrArg Subtype.val h'
      _ ≤ Real.log s.card := by simpa using p.entropy_le_log_card Y
      _ ≤ K := (Real.log_le_iff_le_exp hs).mpr hK

local instance : HProd where
  fresh p X β _ _ := by
    simpa [shannon_unif,Nat.card_eq_fintype_card] using p.entropy_prod (unif β) X id
  full α _ _ := by simp [shannon_unif,Nat.card_eq_fintype_card]

public theorem frameAPI : FrameAPI := Frame.prove

public theorem exposureAPI : ExposureAPI := prove_exposure

public theorem rawAPI : RawAPI := prove_raw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
