module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Gauge

/-!
# Reel profiles; aligning by a dot lower bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Logic.Langlands.Pulse

variable [Scope] [Clock] {L : ∀ [Tick], Mill}

omit [Clock] in
lemma Mill.rank_board (h : Often L.Works) : Often (L.F.board.rank = 1) := by
  pulse [h] with w; exact w.sound.board_rank

omit [Scope] [Clock] in
private lemma num {K} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {g x y a b l p q r : K}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x + a/2 ≤ l + p) (hy : y + b/2 ≤ l + p)
    (hg : 0 ≤ g) (he : g ≤ x+y-2*(l-q)) (hr : r = 4*p + 4*q) :
    g ≤ r ∧ a ≤ r ∧ b ≤ r ∧ |x-l| ≤ r ∧ |y-l| ≤ r := by
  rw [abs_le,abs_le]
  grind

namespace Reel.Framed

variable {C : ∀ [Tick], Climate L.S}
    {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {J : Type} [Fintype J] [Nonempty J]
    {s : Side} {R : ∀ [Tick], Reel L D s J} {S : ∀ [Tick], Reel L D .high J}
    {η : HR}

lemma level (hs : Framed C S η) : Nat.card J * ink S.level = ink D.f - ink D.l := by
  rw [← ink_nat_mul, ← ink_sub]
  apply ink_congr
  pulse [hs.cal.1] with h
  exact Drum.Size.high h

lemma error_nonneg (hr : Framed C R η) : 0 ≤ η := by
  obtain ⟨_, P, h, e, -⟩ := hr.cal
  refine le_trans ?_ e
  apply ink_nonneg
  pulse [h] with h
  exact mul_nonneg (sq_nonneg _) (h (Classical.ofNonempty)).1

variable (hr : Framed C R η) (h : Often L.Works) (g : Gauge D C)
variable [FrameAPI]
include hr h g

lemma profile : ProfileBound D C (copies (Nat.card J) s) R.z (12 * (Nat.card J : HR)^2 * η) :=
  FrameAPI.frame g.drum h g.climate _ _ hr.ready hr.steam hr.cal

lemma tune : InTune D C R.z (copies (Nat.card J) s * ink D.f - ink D.l) :=
  g.profile (Mill.rank_board h) (hr.profile h g)

lemma axis : InTune D C (R.center C) (-ink D.l) :=
  g.center (Mill.rank_board h) _ (hr.tune h g)

lemma defect : dot (R.center C) (R.center C) +
    gap2 (R.center C + L.F.board.play (D.low C)) 0 / 2 ≤ ink D.l + 12 * (Nat.card J : HR)^2 * η := by
  rw [dot_self]
  exact (hr.profile h g).defect

omit hr in
lemma align_of_crossing {Q : ∀ [Tick], Reel L D .low J}
    (hq : Framed C Q η) (hs : Framed C S η)
    {ε : HR} (he : 0 ≤ ε)
    (hx : (Nat.card J : HR)^2 * (ink S.level - 2*ε) ≤ dot Q.z S.z) :
    Aligned C Q S ((Nat.card J : HR)^2 * (8*ε + 48*η)) := by
  have dp : ink D.l - (Nat.card J : HR)^2 * (2*ε) ≤ dot (Q.center C) (S.center C) := by
    unfold Reel.center
    have ax := hs.axis h g
    unfold Reel.center at ax
    rw [(hq.tune h g).center_dot ax,
      dot_comm, (hs.tune h g).center_dot (hq.tune h g), dot_comm]
    simp only [copies, Nat.cast_one]
    linarith only [hx, congrArg (fun x : HR => Nat.card J * x) hs.level]
  have e : (Nat.card J : HR)^2 * (8*ε + 48*η) =
      4*(12*(Nat.card J : HR)^2*η) + 4*((Nat.card J : HR)^2*(2*ε)) := by ring
  have en := hq.error_nonneg
  obtain ⟨a,b,c,d,f⟩ := num (by positivity) (by positivity)
    (gap2_nonneg _ _) (gap2_nonneg _ _) (hq.defect h g) (hs.defect h g)
    (gap2_nonneg (Q.center C) (S.center C)) (by rw [gap2_eq]; gcongr) e
  exact ⟨a,b,c,d,f⟩

end Reel.Framed

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
