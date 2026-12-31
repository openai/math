module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Crossing
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Align
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tetrad
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stroke.Carrier
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Relay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutGeometry

/-!
# Returning by a shim reel
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

section

variable [Scope] [Clock] {L : ∀ [Tick], Mill}
    {C : ∀ [Tick], Climate L.S}
    {J : Type} [Fintype J] [Nonempty J]
    {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {S : ∀ [Tick], Reel L D .high J}
    {b c : ∀ [Tick], Band} {d : ∀ [Tick], Shot}

lemma Seatback.lock (h : Seatback C S b c d) (w : Often L.Works)
    (hb : Bench L .low b) (hc : Bench L .high c) : Lock L (forward b c d) :=
  Lock.forward w hb hc
    (by pulse [h.start,h.valid,h.district] with s v a; exact ⟨s,v,a⟩) h.eqw h.delay

lemma Seatback.tow (h : Seatback C S b c d) (hs : Reel.Runs C S) :
    Tow L (forward b c d) (S.recipe C) := by
  refine ⟨rfl, ?_, ?_, h.small, h.budget⟩
  · pulse [hs.journey.good,h.right] with v r
    exact fun i => r.mono_left (v.within i).subset
  · pulse [hs.journey.good,h.left] with v r
    exact fun i => r.mono_left (v.within i).subset

namespace Reel

variable {η κ : HR} [FrameAPI]
variable (g : Gauge D C)

include g

lemma seat (hs : Framed C S η) {u : ∀ [Tick], Lane}
    (l : Lock L u) (t : Tow L u (S.recipe C)) :
    Hazy ((u.lhs L).flag (S.center C)) ((u.rhs L).flag (S.center C)) ∧
    gap2 ((u.rhs L).flag (S.center C) + (u.Z L).play (D.low C)) 0 =
      gap2 (S.center C + L.F.board.play (D.low C)) 0 := by
  obtain ⟨eq,save⟩ := l.tow t hs.ready hs.steam
  have ax := hs.tune l.works g
  have r := ax.preserve_center g.opp l.rank l.rhs (copies (Nat.card J) .high)
  unfold center
  constructor
  · refine (ax.preserve_center g.opp l.rank l.lhs _).trans (Hazy.trans ?_ r.symm)
    exact eq.plus (Hazy.refl _)
  · have br := works_rank l.works
    rw [← dot_self,← dot_self,dot_plus,dot_plus,l.rhs.self,g.root_power br,g.root_power l.rank,
      ax.center_dot (g.root br),r.gsubst_dot (g.root l.rank).along.tame,
      (ax.preserve g.opp l.rank l.rhs).center_dot (g.root l.rank), save]
    exact mild_tag g.climate _ (g.drum.size.of_le (by pulse; exact D.l_nonneg) (by pulse; exact D.l_le))

variable {s t : Side} (w : Often L.Works)

/- Replacing the board by the returning shim. -/
include w in
lemma anticipate {R : ∀ [Tick], Reel L D s J}
    (hr : Framed C R η) (hs : Framed C S η)
    {x : ∀ [Tick], Stroke L D t b} (hx : Stroke.Lit C x)
    (size : Moderate κ (ink D.f))
    (step : Negligible κ (gap2 (R.center C) (S.center C))) :
    Negligible κ (dot ((L.atBand t b).flag R.z) (x.flag C) -
      copies (Nat.card J) s * ink x.level - dot ((L.atBand t b).flag (S.center C)) (x.flag C)) := by
  have ax := hr.tune w g
  have p := hx.bench.preserve (A := A) w
  have r := hx.bench.rank w
  obtain ⟨e,bx⟩ := Stroke.axis x g w hx.bench
  rw [← (ax.preserve g.opp r p).center_dot bx,
    ← (ax.preserve_center g.opp r p _).gsubst_dot bx.along.tame]
  exact Tame.faint (p.tame (hr.axis w g).along.tame) (p.tame (hs.axis w g).along.tame)
    bx.along.tame (size.of_le (power_nn _) (e.le.trans (Stroke.bound_level _)))
    (step.mono (leO_of_le (gap2_nonneg ..) (p.dist_sq ..)))

variable [EN.PredictionResults]

/-- Recovery from two favorable slot pairings. -/
lemma recover {u : ∀ [Tick], Lane}
    (hs : Framed C S η)
    (l : Lock L u) (t : Tow L u (S.recipe C))
    {x : ∀ [Tick], Stroke L D u.s u.b} {y : ∀ [Tick], Stroke L D u.t u.c}
    (k : Often x.Kept)
    (size : Moderate κ (ink D.f))
    (cold : Negligible κ (gap2 (S.center C + L.F.board.play (D.low C)) 0))
    (up : ∃ e, Negligible κ e ∧ -e ≤ dot ((L.atBand u.t u.c).flag (S.center C)) (y.flag C))
    (down : ∃ e, Negligible κ e ∧ -e ≤
      ink x.level + ink D.l - ink D.f + dot ((L.atBand u.s u.b).flag (S.center C)) (x.flag C)) :
    ∃ δ : HR, Negligible κ δ ∧ ink y.level - δ ≤ ink (hit u.d (x.flag C) (y.flag C)) := by
  obtain ⟨eq,save⟩ := seat g hs l t
  obtain ⟨a,b⟩ := Stroke.carrier g l k y
  obtain ⟨ex,bx⟩ := Stroke.axis x g l.works l.b
  obtain ⟨ey,by'⟩ := Stroke.axis y g l.works l.c
  have hx := l.left.tame bx.along.tame
  have mx := size.of_le (power_nn _) (ex.le.trans (Stroke.bound_level x))
  have my := size.of_le (power_nn _) (ey.le.trans (Stroke.bound_level y))
  obtain ⟨δ,n,h⟩ := tetrad hx (l.right.tame by'.along.tame) (g.root l.rank).along.tame
    (l.rhs.tame (hs.axis l.works g).along.tame) (κ := κ)
    (by rw [l.left.self]; exact mx) (by rw [l.right.self]; exact my)
    (by rw [save]; exact cold) (by
      obtain ⟨e,m,h⟩ := up
      refine ⟨e,m, h.trans ?_⟩
      simp only [Lane.rhs, Beam.flag_comp]
      exact l.right.le ..) (by
      obtain ⟨e,m,h⟩ := down
      refine ⟨e,m,?_⟩
      rw [a, ← eq.gsubst_dot hx]
      simp only [Lane.lhs, Beam.flag_comp]
      exact h.trans (add_le_add le_rfl (l.left.le ..)))
  exact ⟨δ,n, (sub_le_sub_right b _).trans h⟩

end Reel
end

public theorem corner_of_frames [FrameAPI] [EN.PredictionResults] : CornerAPI where
  crossing := by
    intro _ _ _ w _ hc _ _ _ _ _ hd _ _ _ hd' _ _ hr hs _ _ _ he t
    exact Reel.crossing w hc hd hd' hr hs he t
  align := by
    intro _ _ _ w _ hc _ _ _ _ _ hd _ _ _ _ he hr hs t
    apply Reel.Framed.align_of_crossing w ⟨hd,hc⟩ hr hs he
    simpa using Reel.crossing w hc hd hd hr.toRuns hs.toRuns he t
  fourth := by
    intro _ _ L w C hc J _ _ A D hd R S S' η hr hs hs' b c d hb x y hx hk hy ε he
      up down κ size fee left right cold
    have g : Gauge D C := ⟨hd,hc⟩
    have e : Negligible κ (Nat.card J * (ε + ε)) :=
      (limited_natCast _).moderate.mul_negligible (fee.add fee)
    refine Reel.recover g hs' (hb.lock w hx.bench hy.bench) (hb.tow hs'.toRuns)
      (x := x) (y := y) hk size cold ?_ ?_
    · refine ⟨_, e.add (Reel.anticipate g w hr hs' hy size left), ?_⟩
      simp only [forward,copies]
      linarith! only [Reel.send_up w hc hd hr.toRuns hy he up]
    · refine ⟨_, e.add (Reel.anticipate g w hs hs' hx size right), ?_⟩
      simp only [forward,copies,Nat.cast_one]
      linarith! only [Reel.send_down w hc hd hs.toRuns hx he down, hs.level]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
