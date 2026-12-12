module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Groups.RSys.PureMHS

/-!
# Smooth projective frames

The arch system is pure, with Hodge indices in the expected bounds.
-/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell.Frames

open Groups RSys

variable [Geo.Mixed] [MumfordTate.FrameMixed]
variable {k : Type} [Field k] {s : k →+* ℂ} {i : ℤ} {X : SchFT k}
  [Smooth X.π] [IsProjective X.π]
  {n : Type} [Fintype n] [DecidableEq n]
  (r : (single X).Frames s i n) (K : IntermediateField ℚ ℂ)

/-- Purity in the smooth projective case. -/
lemma arch_pure : (r.arch K).PureWeight id i := by
  apply pureWeight_of_W <;> rw [arch_W, W]
  · rw [projective_W_bot _ _ _ (by omega)]
    exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective
  · rw [projective_W_top _ _ _ le_rfl, Submodule.comap_top]

lemma arch_piece_conj (j) :
    conjSub ((r.arch K).hodgePiece id j) = (r.arch K).hodgePiece id j.swap :=
  (r.arch_pure ⊤).conjSub_hodgePiece (r.arch_hasMHS .top).isMHS _

lemma arch_piece_zero {j : ℤ × ℤ} (h : ¬ (j.1 + j.2 = i ∧ 0 ≤ j.1 ∧ 0 ≤ j.2)) :
    (r.arch K).hodgePiece id j = ⊥ := by
  by_cases hw : j.1 + j.2 = i
  swap; · exact (r.arch_pure K).hodgePiece_eq_bot (Ne.symm hw)
  have gt (a : ℤ × ℤ) (h : i < a.1) : (r.arch K).hodgePiece id a = ⊥ := by
    refine bot_unique ((hodgePiece_le_F ..).trans ?_)
    rw [arch_F, F, F_eq_bot_of_lt _ _ _ (fun _ => by simpa)]
    exact (LinearMap.ker_eq_bot.mpr r.bijective_B.injective).le
  by_cases hi : i < j.1
  · exact gt j hi
  rw [← Prod.swap_swap j, ← arch_piece_conj,
    gt j.swap (show i < j.2 by omega), map_bot]

lemma arch_piece_top :
    (r.arch K).hodgePiece id (i,0) = r.F i := by
  rw [← r.arch_F K]
  refine le_antisymm (hodgePiece_le_F ..) (iSup₂_le ?_)
  rintro ⟨p,q⟩ (h : i ≤ p)
  by_cases hw : p + q = i ∧ 0 ≤ p ∧ 0 ≤ q
  · obtain rfl : q = 0 := by omega
    obtain rfl : p = i := by omega
    exact le_rfl
  · rw [arch_piece_zero _ _ hw]
    exact bot_le

end OAI.NumberTheory.Transcendence.Cell.Frames
