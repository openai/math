module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Desk
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools

/-!
# Filling the arena
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open Literal Logic.Langlands.Pulse Real


namespace Desk

private lemma follow [Scope] [Clock] {L : ∀ [Tick], Mill}
    {s : Side} {b c : ∀ [Tick], Band} {F G : (∀ [Tick], Nat.Primes) → Prop}
    (r : Route L s b c F) (h : ∀ p, F p → G p) : Route L s b c G := by
  obtain ⟨l,Z,z,j⟩ := r
  exact ⟨l,Z,z, fun p u e => h p (j p u e)⟩

def kit [Scope] [Clock] [Tick] {M : Mission} (d : ℕ) (t : Ticket) (L : Stage M)
    {S : Sheet M} {A : Alphabet} (a : Setup S t.bonus.V A) (bot : Bot L.toMill) :
    Kit (t.arena M d) L.toMill a.D (Axis M) where
  R := a.lowReel L d bot
  S := a.highReel L d bot
  R_band _ := rfl
  S_band _ := rfl
  x := a.probe L d (t.arena M d).start t.bonus.u
  y := a.high L d (t.arena M d).right true

variable [Scope] [Clock] {M : Mission} {d : ℕ} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR} {k : ℝ} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {S : ∀ [Tick], Sheet M} {A : ∀ [Tick], Alphabet}
  {a : ∀ [Tick], Setup S t.bonus.V A}

variable (s : Desk d t shallow κ k L P a)
include s

structure Access (_s : Desk d t shallow κ k L P a) : Prop where
  lit {b : ∀ [Tick], Band} (hb : Docked (2*t.span) b) : OpenBand a L d b
  left : Stroke.Lit L.C (a.probe L d (t.arena M d).start t.bonus.u)

variable {bot : ∀ [Tick], Bot L.toMill} {b c : ∀ [Tick], Band}

private lemma framed (e : Engine bot) (v : s.Access) (hb : Docked (2*t.span) b) :
    Reel.Framed L.C ((kit d t L a bot).R b) s.charge ∧
    Reel.Framed L.C ((kit d t L a bot).S b) s.charge :=
  s.data.framed e hb.toWindow (fun i => v.lit (hb.row i)) s.round.stride s.gap
    (s.pays (s.round.price hb))

lemma trail (h : Jump (t.arena M d) L.toMill b c) :
    Route L.toMill .low b c (fun p =>
      ∀ i j : ∀ [Tick], Row, Often (Test M d t.W t.prec (b.cell i) (c.cell j) p (t.tab M d))) :=
  follow h.route fun _ g i j => s.round.test ((s.round.placed_low h.base).row i)
    ((s.round.placed_high h.top).row j) g

private lemma crossed (h : Jump (t.arena M d) L.toMill b c) :
    Reel.Cross L.C ((kit d t L a bot).R b) ((kit d t L a bot).S c)
      (.refl A) (.refl A) s.charge := by
  apply follow (s.trail h)
  intro p g i j u v
  exact s.data.edged ((s.round.placed_low h.base).row i).toWindow
    ((s.round.placed_high h.top).row j).toWindow (g i j) s.covers u.isSome v.isSome

lemma stocked (e : Engine bot) (v : s.Access) :
    Stock L.C (kit d t L a bot) s.charge where
  works := e.works
  climate := by pulse [s.paper.world.valid] with w; exact w.climate
  drum := s.data.good
  error := s.paid.trans s.covers
  low h := (s.framed e v (s.round.placed_low h)).1
  high h := (s.framed e v (s.round.placed_high h)).2
  left := v.left
  kept := by pulse; exact a.probe_kept L d _ t.bonus.u
  right := (v.lit s.round.placed_right).high true
  cross := s.crossed
  up h r := by
    apply follow r
    intro p g i u
    have x := (s.round.placed_low h).row i
    have y := s.round.placed_right
    exact s.data.edged x.toWindow y.toWindow (s.round.test x y g) s.covers u.isSome true
  down h r := by
    apply follow r
    intro p g j v
    have y := (s.round.placed_high h).row j
    exact s.data.probed s.round.placed_left.toWindow y.toWindow
      (s.round.probe_test y g) s.covers v.isSome

end Desk
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
