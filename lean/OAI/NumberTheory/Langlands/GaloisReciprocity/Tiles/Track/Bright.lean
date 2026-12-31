module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Cash
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools

/-!
# Straight sheets support slopes
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open Literal Logic.Langlands.Pulse Real


private abbrev bonusGroup (A : Alphabet) : AddCommGroup A := by
  letI := Fintype.ofFinite A
  letI : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  exact (Fintype.equivFin A).addCommGroup

private lemma sheared {A : Alphabet} [AddCommGroup A] {p : Port A (A.prod A)}
    (h : (∀ b, p.get b = b.2 - b.1) ∨ (∀ b, p.get b = b.2 + b.1)) :
    Sheared p :=
  h.imp_right fun add x => (add x).trans (add_comm ..)

variable [Scope] [Clock] {M : Mission} {d : ℕ} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR} {k : ℝ} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {S : ∀ [Tick], Sheet M} {A : ∀ [Tick], Alphabet}
  {a : ∀ [Tick], Setup S t.bonus.V A}

namespace Desk

lemma accessibility (s : Desk d t shallow κ k L P a) (w : Asphalt L P) :
    s.Access where
  lit h := s.data.asphalt w h.toWindow
  left := s.data.asphalt_probe w s.round.placed_left.toWindow _

variable (s : Desk d t shallow κ k L P (S.straight t.bonus.V t.amp))

private lemma tilted (w : Asphalt L P) {bot : ∀ [Tick], Bot L.toMill} (e : Engine bot) :
    ∃ _ : ∀ [Tick], AddCommGroup (S.Body t.bonus.V),
      Tilt L.C (kit d t L (S.straight t.bonus.V t.amp) bot) s.charge := by
  let v : ∀ [Tick], AddCommGroup t.bonus.V := bonusGroup t.bonus.V
  let b : ∀ [Tick], AddCommGroup (S.Body t.bonus.V) := S.group t.bonus.V
  refine ⟨b,?_,?_⟩
  · pulse
    exact ⟨fun _ _ h => h,S.straight_root _ _⟩
  · intro b c j p h
    exact s.law.slant s.paper w s.tune e (s.round.placed_low j.base).toWindow
      (s.round.placed_high j.top).toWindow s.waived_fee.limited.moderate
      (s.trail j) p (by pulse [h]; exact sheared)
end Desk

lemma Round.bright (r : Round M d t shallow κ)
    (pressure : Pressure) (w : Contest M d t shallow κ)
    (law : Law M d k) (good : Often (S.Valid k t.W t.prec)) (g : Asphalt L t.prec) :
    Landed M d t κ := by
  have s : Desk d t shallow κ k L t.prec (S.straight t.bonus.V t.amp) :=
    ⟨r, law, ⟨g.toWorld,good, by pulse; exact le_rfl, r.prec_huge⟩, by pulse; rfl⟩
  exact s.redeem pressure w (s.accessibility g) (fun e _ => s.tilted g e)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
