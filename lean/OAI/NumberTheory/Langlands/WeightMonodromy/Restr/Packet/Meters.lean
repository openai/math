module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Meter

/-! Meter helpers applied to entropy desk and lawful charts. -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {C : Chart A}

lemma Press.Law.meter (hs : s.Law) (hD : 0 ≤ D) :
    Meter K.d D (s.desk.digit K r.anchor D) where
  nonneg := hD
  mass := by
    rw [Sb.rk_eq, Length.sb_top,(hs.desk.digits ..).len_tile,max_eq_left hD]
  mono := (hs.desk.digits ..).mono_digit D
  len := (hs.desk.digits ..).len_digit D
  len_pack := (hs.desk.digits ..).len_digits D

lemma Chart.Law.meter (h : C.Law) {ν} (hν : FitsCut D ν) :
    Meter K.d (rest D ν) (C.digit ν) where
  nonneg := hν.rest_nonneg
  mass := by rw [Sb.rk_eq,Length.sb_top,h.len hν]
  mono := h.mono_digit hν
  len := h.len_digit hν
  len_pack := h.len_digits hν

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
