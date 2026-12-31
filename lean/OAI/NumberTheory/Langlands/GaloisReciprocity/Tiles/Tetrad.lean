module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.GhostOps

/-!
# Recovering across two nearly opposite insertions
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

variable [Scope] [Clock] {κ : HR}
variable {X : ∀ [Tick], Type*} [∀ [Tick], MetricSpace X]
    [∀ [Tick], Zero X]
    {x y l v : ∀ [Tick], X}

lemma Tame.mag (hx : Tame x) (m : Moderate κ (dot x x)) : Moderate κ (gap x 0) :=
  (moderate_one.add m).of_le (gap_nonneg ..) (by
    rw [← hx.power]; nlinarith [sq_nonneg (1-gap x 0)])

lemma Tame.small_gap (hx : Tame x) (hy : Tame y) (m : Negligible κ (gap2 x y)) :
    Negligible κ (gap x y) :=
  negligible_of_sq (by rw [hx.gsq hy]; exact m)

variable [∀ [Tick], CAT0Cone X]

lemma Tame.faint (hx : Tame x) (hl : Tame l) (hy : Tame y)
    (my : Moderate κ (dot y y)) (m : Negligible κ (gap2 x l)) :
    Negligible κ (dot x y - dot l y) := by
  refine ((hx.small_gap hl m).mul_moderate (hy.mag my)).mono ?_
  exact leO_of_abs_le ((dot_lip (hx.mgap hl) hy).trans (le_abs_self _))

variable [∀ [Tick], Add X] [∀ [Tick], SectorPlus X]

private lemma rot (x l v : ∀ [Tick], X) :
    gap2 (x+l+v) x ≤ gap2 (v+l) 0 +
      2*((dot (x+l) (v+l) - dot l (v+l)) - (dot x l + dot v x)) := by
  rw [gap2_eq,dot_plus,dot_plus,← dot_self,dot_plus,dot_comm l (v+l),dot_plus_right]
  rw [dot_comm (x+l) (v+l)]
  have a := dot_super (x+l) v x
  rw [dot_plus_left,dot_comm l x] at a
  have b := dot_super v l (x+l)
  rw [dot_comm v,dot_comm l,dot_plus_right] at b
  linarith only [a,b]

theorem tetrad (hx : Tame x) (hy : Tame y) (hl : Tame l) (hv : Tame v)
    (mx : Moderate κ (dot x x)) (my : Moderate κ (dot y y))
    (cold : Negligible κ (gap2 (v+l) 0))
    (up : ∃ e, Negligible κ e ∧ -e ≤ dot v y)
    (down : ∃ e, Negligible κ e ∧ -e ≤ dot x l + dot v x) :
    ∃ δ, Negligible κ δ ∧ dot (x+l) y - δ ≤ dot x y := by
  obtain ⟨e,ee,he⟩ := up
  obtain ⟨f,ff,hf⟩ := down
  have p := hx.plus hl
  have q := hv.plus hl
  have bd : gap (x+l) l ≤ gap x 0 := by
    apply gap_le_of_sq
    rw [gap2_eq,dot_plus,dot_plus_right,← dot_self]
    linarith
  have n := ((hx.mag mx).of_le (gap_nonneg ..) bd).mul_negligible (q.small_gap tame_zero cold)
  have h : Negligible κ (gap2 (x+l+v) x) := by
    refine (cold.add ((n.add ff).add (n.add ff))).mono (leO_of_le (gap2_nonneg ..) ?_)
    have t := (abs_le.mp (dot_lip (p.mgap hl) q)).2
    linarith only [hf,t,rot x l v]
  refine ⟨_, ((p.plus hv).faint hx hy my h).add ee, ?_⟩
  linarith only [he, dot_super (x+l) v y]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
