module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CreditLicense
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Booth.Delegates.Delegate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricCredit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGCash
import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongWeak

/-! # Bids are tapes -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
    {σ : Type} [Finite σ] {Y : Deck O σ}
    {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {ct : Y.Activation r C} {cr : Y.Crest ct} {P : Y.Spar}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {L : EPicR s.gd}
    {vertical : Tariff Y D C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}

theorem creditDelegates [Deck.LyricCredit R] [ReadingAPI] [MotionAPI]
    (hy : Y.Valid) (v : W.Valid)
    (cert : (creditLicense R).Certifies cr P vertical)
    (pos : L ∈ s.gd.positive) :
    (W.counter cr s vertical Z L).Delegates (W.outlet cr s Z (price L)) where
  ball := rfl
  safe h := h
  tape := by
    rintro ℓ m _ ⟨loc,w,α,V,u,k,wind,le,eq⟩
    refine World.honor wind ((cert.2 α V k).credit hy cert.1) eq v loc ?_
    intro _ _ b hb _
    rw [price_eq L b hb]
    refine ⟨(b.song.pixel s hb).degreeR_nonneg (GD.positive_weak pos),?_⟩
    have k := (b.song.pixel s hb).degreeR_nonneg le
    erw [map_sub,sub_nonneg,CFF.Song.degreeR_pull,CFF.Song.map_pixel] at k
    have nz : (1 : ℕ∞) ≤ O.level := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne O.level)
    rw [← b.degree_cash nz, ← map_add]
    exact k

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
