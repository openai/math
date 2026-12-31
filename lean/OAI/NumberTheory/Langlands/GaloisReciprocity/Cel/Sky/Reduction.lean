module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Atmosphere
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Climate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.ContactClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Sweep
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Cast

/-! Cells through the mixed inequality. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open ArithmeticIntersections

theorem field_reduction (h : Packet.Station.Theorem) : FieldTarget := by
  refine field_of h contact_result ?_
  intro K _ _ _ _ _ _ _ _ C _ _ _ _ _ _ l D E hE h
  obtain ⟨p,hp⟩ := h.wide hE
  exact ⟨p, hp.plays, hp.mixed⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
