module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI
public import OAI.NumberTheory.Langlands.Matinee
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.TitlePeel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Booth
import OAI.NumberTheory.Langlands.GaloisReciprocity.PrintMove
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Interlace

/-!
# Cinema proof

Assembly relative to interfaces.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections Seat Arith

variable {R : Arith} [Ambient R] [Full R] [Trimmed R]
variable [MatineeAPI] [EvalRank] [SpCylAPI]

namespace Backstage

variable {g : Geo} {k : Seat R g.K} {M : MountOp g.S R} {P : k.Peeler} {D : LowDeck k M g.F}
variable (H : ∀ p, g.K.good p → Backstage g D P p) (hm : M.Valid)
include H hm

theorem window (w : Window) (b : Box) :
    ∃ v : Aperture g b,
      g.K.good w.p → v.Sound w.p ∧ ∀ {u}, (g.box .low b).thick.mass < u →
        Nonempty (v.Print D w u) := by
  by_cases hp : g.K.good w.p
  · have h := H w.p hp
    obtain ⟨u, hu⟩ := exists_gt (g.box .low b).thick.mass
    have z := h.showing (Watches.box g.K w.p b) hu
    obtain ⟨T⟩ := z.stop.setUp hm u (-w.b) (-w.a)
    obtain ⟨v,hv,π⟩ := booth h.slotLaw h.deck w b T z
    refine ⟨v, fun _ => ⟨hv, fun {u'} hu' => ?_⟩⟩
    obtain ⟨π⟩ := π
    obtain ⟨T'⟩ := z.stop.setUp hm u' (-w.b) (-w.a)
    exact π.move h.deck T' z hu'
  · exact ⟨{
      Pane := g.Addr
      ray := fun i _ => i
      scene := g.scene (g.box .low b)
      beam := .id _
    }, fun e => (hp e).elim⟩

theorem skyview : ∃ κ : Skyview g, κ.Sound ∧ κ.Views D := by
  choose κ h using window H hm
  exact ⟨κ, fun w hp b => (h w b hp).1, fun w hp b => (h w b hp).2⟩

theorem nesting (he : D.Exposed) : g.Nesting := by
  intro v hp hc
  have h := H v.p hp
  obtain ⟨w,t,r⟩ := hc.position h.toValid hp
  have z := h.showing (Watches.box g.K v.p v.center) r.first.broad_left
  obtain ⟨T⟩ := z.stop.setUp hm w (-t) 0
  exact r.forum h.slotLaw h.deck he T z

end Backstage

public theorem CinemaAPI.of_lens [RawAPI] [CloseupAPI] [PeelAPI] : CinemaAPI where
  cinema g k M P D span hk hm hp hs hd hc := by
    have law := RawAPI.laws hk
    have H (p) (good : g.K.good p) : Backstage g D P p := by
      have ret := hk.retained good
      exact ⟨⟨law, ret, PeelAPI.calculus hk hp, PeelAPI.lcalculus hk hp ret⟩,
        (CloseupAPI.closeup hk hp).toPaneLaw, (hk.station ret).silver hm,
        span, good, hs, hd, hc⟩
    refine ⟨?_, Backstage.titlePeel H, Backstage.skyview H hm, Backstage.nesting H hm⟩
    intro p good d F watch w wide
    exact ((H p good).showing watch wide).titleLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
