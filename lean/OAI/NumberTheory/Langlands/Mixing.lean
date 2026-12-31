module

public import OAI.NumberTheory.Langlands.Law.Comparison
import OAI.NumberTheory.Langlands.SeedTransport
import OAI.NumberTheory.Langlands.UFrame.RankedFlat

/-! Mixing theorem (P4 neutral:mixing) via stable comparison. -/

public section
namespace OAI.NumberTheory.Langlands.Law

variable [Serre.Available.{0}] {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  [TensorMeasured A] {I : Type} {U : UFrame I}

theorem StableIso.flatten {F G : AF C (Step U A)} (h : StableIso F G) :
    ∃ (J : Type) (V : UFrame J) (r : V.Reindex U),
      BatteryIso (F.seq (r.ranked _)) (G.seq (r.ranked _)) := by
  obtain ⟨_,V,h⟩ := h
  refine ⟨_,_,V.bindSndConst U, ?_⟩
  rw [← V.rankedDiag_seq_flat U (fun _ => A)]
  exact h.post (V.rankedFlatT _ _) (V.rankedFlat_scales _ _)

omit [Tensor A] [TensorMeasured A] in
theorem _root_.OAI.NumberTheory.Langlands.HasSeed.step [QLinear A] (hs : HasSeed A) (U : UFrame I) :
    HasSeed (Step U A) :=
  hs.transport (U.rankedDiag_scales A) zero_lt_one

variable [QLinear A] [AllLengths A]

theorem Descends.compare [ComparisonAPI] (hs : HasSeed A)
    {L : TLaw C A} {F G : AF C (Step U A)} (h : Descends L F) (k : Descends L G) :
    ∃ (J : Type) (V : UFrame J) (r : V.Reindex U),
      BatteryIso (F.seq (r.ranked _)) (G.seq (r.ranked _)) :=
  (ComparisonAPI.compare (hs.step U) (h.eq k)).flatten

/-- Existence and uniqueness up to common step and battery. -/
structure Mixing (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] [TensorMeasured A] : Prop where
  existence {C : Ac.{0}} {L : TLaw C A} (h : Realizable L) :
    ∃ (I : Type) (U : UFrame I) (F : AF C (Step U A)), U.CI ∧ Descends L F
  uniqueness {C : Ac.{0}} {L : TLaw C A} {I J : Type} {U : UFrame I} {V : UFrame J}
      {F : AF C (Step U A)} {G : AF C (Step V A)}
      (h : Descends L F) (k : Descends L G) :
    ∃ (K : Type) (W : UFrame K) (r : W.Reindex U) (s : W.Reindex V),
      BatteryIso (F.seq (r.ranked _)) (G.seq (s.ranked _))

theorem proveMixing [ComparisonAPI] [LadderAPI] (hs : HasSeed A) : Mixing A where
  existence h := h.descends hs
  uniqueness {_ _ _ _ U V _ _} h k := by
    let f := U.prodFst V
    let g := U.prodSnd V
    obtain ⟨_,_,r,b⟩ := Descends.compare hs (h.reindex f) (k.reindex g)
    refine ⟨_,_,f.comp r,g.comp r,?_⟩
    rw [← f.ranked_seq, ← g.ranked_seq]
    exact b

end OAI.NumberTheory.Langlands.Law

