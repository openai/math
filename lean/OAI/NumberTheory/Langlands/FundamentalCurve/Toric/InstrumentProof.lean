module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Decode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Instrument
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Strings.StringsPlay
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PingRate

/-!
# From decode-ready dial to separating instrument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections Arith
variable {R : Arith} [Coherent R] [NeutralTensor R]

theorem separation_of_decodes {H : Axes R} (w : Writers R) (h : Decodes H) :
    Separation H := by
  obtain ⟨m,hm⟩ := exists_nat_ge bigDial
  obtain ⟨l,S,hdec⟩ := h m hm
  obtain ⟨T,i,good,w⟩ := w _ (pingRate_pos hm)
  refine ⟨l, ?_⟩
  intro ε he U
  obtain ⟨p,rfl,hu⟩ := Loom.exists_size m hm (max (max U S) (max l.n (4/ε)))
  obtain ⟨⟨hu,hs⟩,hl,he'⟩ :
      (U ≤ p.s.u ∧ S ≤ p.s.u) ∧ (l.n ≤ p.s.u ∧ 4/ε ≤ p.s.u) := by
    simpa only [max_le_iff] using hu
  have hε := (div_le_comm₀ he p.pos).mp he'
  let q : Strings T p (T.page p.Word) (T.page p.Pair) :=
    ⟨T.leaf _,T.leaf _,i,good,w⟩
  obtain ⟨_,_,d,x,ready⟩ := hdec _ p.hasRoom hs i w q.pair q.word _ p.digit_bound
  refine ⟨_,p.era ?_,hu,_,q.plays d x ready hε hl⟩
  exact (div_le_div_of_nonneg_right (by norm_num) p.pos.le).trans hε


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
