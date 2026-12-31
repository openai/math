module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MagmaService
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Kitchen
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.GaloisReciprocity.Budget
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MagmaWeather

/-! Feeding valid shoots to Magma. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
open ArithmeticIntersections Arith

public theorem feed [HaveTiltTrick] [HaveStageBudget]
    [Seat.RawAPI] [Seat.CloseupAPI] [CinemaAPI] [WeatherProof]
    (h : Oven Bake) : MagmaService where
  serve u hu := by
    let := hu.base
    let := hu.emitter
    let := hu.tower
    let := hu.atlas
    let := hu.unit
    obtain ⟨C,b⟩ := stageBudget (T := u.T) ⊥
    refine ⟨_, h.magma u.B u.E (zero_lt_one.trans_le b.one_le), ?_⟩
    intro c _ s p span
    have k := c.seat_valid u.A
    obtain ⟨ti,pe,⟨sky,sound,view⟩,nest⟩ :=
      CinemaAPI.cinema (s.geo p) span k hu.mount s.peeler s.sound.toSlotLaw
        (s.deck .low) (s.clings .low)
    have l := Seat.RawAPI.laws k
    have w := Seat.CloseupAPI.closeup k s.peeler
    obtain ⟨q,v⟩ := hu.spools c
    refine ⟨⟨c.seat u.A, u.b, s.D .low, q, sky⟩, ?_, s.sound, nest s.exposed,
      l, span, u.A.uses, w.toPaneLaw, hu.mount, s.deck .low, s.exposed,
      s.exposed.honest.fair, s.mantle, v, sound, w.cancel, view, ti, pe⟩
    exact ⟨fun d x => (b.format c d x).1, fun d x => (b.format c d x).2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
