module

public import OAI.NumberTheory.Langlands.RawPP.Length.PPRank
public import OAI.NumberTheory.Langlands.SylvBasic
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.CutsModel

/-!
# Sylvester rank from PP length
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

theorem RawPP.Length.Mono.isSylv {S : PP C} {L : S.Length G} (h : L.Mono) :
    IsSylv L.rank where
  zero _ _ := by simp [rank]
  seq_left _ _ := by
    rw [rank, S.map_seq]
    exact h.map_le ..
  seq_right _ _ := by
    rw [rank, S.map_seq]
    exact h (S.map_mono _ le_top)
  diag f g := by
    have e : S.map (bip.map f g) ⊤ = S.prod (S.map f ⊤) (S.map g ⊤) := by
      simp [pp_chase, RawPP.prod]
    rw [rank, e, L.prod]
    rfl
  upper {X Y Z W} f t g := by
    let R := S.map (bip.upper f t g) ⊤
    change _ ≤ L R
    rw [L.add snd R]
    apply add_le_add
    · rw [rank, ← L.map_inl W]
      apply h
      dsimp only [R]
      simp [pp_chase]
      exact fun a => ⟨a,0,by simp⟩
    · apply h
      dsimp only [R]
      simp [pp_chase]

theorem RankPP.isSylv (S : RankPP C G) : IsSylv S.len.rank :=
  S.mono.isSylv

end OAI.NumberTheory.Langlands
