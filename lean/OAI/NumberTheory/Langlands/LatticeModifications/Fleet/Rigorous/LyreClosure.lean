module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lyre
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.BoxCouplet
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good.VocalContact
import OAI.NumberTheory.Langlands.BT.CAT

/-! Closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

set_option autoImplicit false

universe u

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

theorem Rigorous.lyre (hf : f.Rigorous) (l : S.Scope p) :
    f.Lyre.{u} l := by
  intro I U y r A hr ε he
  obtain ⟨δ, _, h⟩ := hr.lyric he
  filter_upwards [h] with i h
  intro C _ _ _ _ _ _ _ D hd X Y H hp hu P
  obtain ⟨q,hq,rfl⟩ := hf.member hd
  let := hq.scalar
  have hxy := h.dyad q (hq.vocal.rankLaw ..) (hq.vocal.contactLaw q.choir q.tuner)
    hp (hu.fair hp h.nonneg) P
  rw [Station.cut_tip_zero] at hxy
  exact hxy.bill

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet

