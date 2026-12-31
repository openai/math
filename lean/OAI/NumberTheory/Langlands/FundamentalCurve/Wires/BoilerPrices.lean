module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Fee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.SampleWord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.TariffBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.LiftBasic

/-! # Amplification invariance of wire fees -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open ArithmeticIntersections
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {R : Arith} {X Y : W.C} {b : W.Boiler R}
  {ℓ : Arith.TorsionLength R}

namespace Boiler.Valid
variable (hb : b.Valid)
include hb

public lemma integral {f : Mor X Y} (hf : W.score.Clear f) :
    (b.bundle X).form.Integral (b.bundle Y).form (b.take f) := by
  rw [← Arith.Form.pole_eq_zero,hb.pole hf.rat,hf.ht,ENNReal.ofReal_zero]

variable [W.Laws] {i : IsoA X Y}

@[expose] public def iso (hi : W.score.rat i.hom) :
    IsoA (b.bundle X).gen (b.bundle Y).gen where
  hom := b.take i.hom
  inv := b.take i.inv
  hom_inv := by rw [← hb.seq hi ((W.inverse i).rat hi), i.hom_inv, hb.aid]
  inv_hom := by rw [← hb.seq ((W.inverse i).rat hi) hi, i.inv_hom, hb.aid]

public lemma reframe (hi : W.score.Clear i.hom) :
    (b.bundle X).form.reframe (hb.iso hi.rat) = (b.bundle Y).form :=
  (Arith.Form.reframe_eq_iff ..).mpr ⟨hb.integral hi,hb.integral (W.clear_inv hi)⟩

public lemma fee_conj (t : ℓ.Tariff) (hi : W.score.Clear i.hom)
    {f : Mor X X} (hf : W.score.rat f) :
    b.fee ℓ (i.inv ≫ₐ f ≫ₐ i.hom) = b.fee ℓ f := by
  rw [fee,fee,W.size_iso i]
  congr 2
  symm
  apply t.transport (hb.reframe hi) (hb.reframe hi)
  rw [hb.seq (W.clear_inv hi).rat (W.seq.rat hf hi.rat), hb.seq hf hi.rat]
  exact ((hb.iso hi.rat).hom_inv_seq _).symm

public lemma fee_whisker (ht : b.Tensorial) (t : ℓ.Tariff) (hp : 0 < W.size Y)
    {f : Mor X X} (hf : W.score.rat f) :
    b.fee ℓ (f ▷ₐ Y) = b.fee ℓ f := by
  obtain ⟨i,hi,hn⟩ := ht X Y
  have e := hn hf (W.clear_aid Y).rat
  rw [hb.aid] at e
  have pf : (b.bundle X).form.pole (b.bundle X).form (b.take f) < ⊤ := by
    rw [hb.pole hf]; exact ENNReal.ofReal_lt_top
  rw [fee,fee,← t.transport hi hi e,t.whisker pf,hb.rank,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le,W.size_tensor,mul_div_mul_right _ _ hp.ne']

end Boiler.Valid

open Shadow

public theorem Frame.Sound.agrees_fee [W.Laws] {P : Pool W.Live} {d : Model k P}
    {F : W.Frame d} (h : F.Sound) (hb : b.Valid) (ht : b.Tensorial) (t : ℓ.Tariff) :
    F.Agrees b ℓ (F.fee b ℓ) := by
  refine h.lift_rel (fun _ f x => W.score.rat f → x = b.fee ℓ f)
    (fun _ => b.fee ℓ) ?_ (fun _ _ _ => rfl)
  intro x w v Y i p hi _ f
  have he := W.transport hi hi
  have hw := W.whisker (X := w.obj) (Y := w.obj) Y p
  dsimp only
  rw [he.rat_iff,hw.rat_iff]
  refine forall_congr' fun hf => ?_
  rw [hb.fee_conj t hi (hw.rat hf), hb.fee_whisker ht t p hf]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires

/-! # Pool pricing theorem -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Good

open Shadow ArithmeticIntersections

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R} [W.Laws] [s.Play d]
variable {R : Arith} {b : W.Boiler R} {ℓ : Arith.TorsionLength R}

/-- Wire meters inherit pricing. -/
public theorem priced_wire (h : F.Good s) (hp : (s.meter k).Priced)
    {X : W.C} (hx : 0 < W.size X) : (W.meter X).Priced := by
  have := hp.regular
  have := hp.carries
  have := h.regular_wire hx
  obtain ⟨i,hi⟩ := P.wire_onto ⟨X,hx⟩
  have he := h.place_embeds (P.single _ _ hi)
  exact ⟨inferInstance, he.carries (fun _ => he.height)⟩

public theorem carries_fee (h : F.Good s) [(s.meter k).Regular]
    (hb : b.Valid) (ht : b.Tensorial) (t : ℓ.Tariff) :
    (s.meter k).Carries (F.fee b ℓ) :=
  h.carries_of_agrees hb (h.toSound.agrees_fee hb ht t) (t.pays _)

omit [s.Play d] in
public theorem agrees_height (h : F.Good s) (hb : b.Valid) (t : ℓ.FullTariff) :
    F.Agrees b ℓ (s.meter k).height := by
  intro w f hf
  rw [Boiler.fee,t.full,hb.pole hf,ENNReal.toReal_ofReal (W.score.height_nonneg hf),div_eq_mul_inv]
  exact (h.pres w).height hf

public theorem priced (h : F.Good s) [Uncountable k] [d.Pencils]
    (hb : b.Valid) (t : ℓ.FullTariff) : (s.meter k).Priced := by
  have := s.regular_meter
  exact ⟨inferInstance, h.carries_of_agrees hb (h.agrees_height hb t) (t.toTariff.pays _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Good
