module

public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import OAI.NumberTheory.Langlands.TFun.ArrowCofinal
public import OAI.NumberTheory.Langlands.AF.GenerationDef

/-!
# Envelopes of compatible laws (statement)

The envelope theorem replaces a compatible law over a coefficient category
`A` on a diagram shape `C` with action by an abelian category with length and
biexact action, such that its internal law over `A` is realizable.
The functor from `C` respects actions and preserves the law. Moreover it
PP-generates the envelope, which together with rank preservation determines
the envelope up to equivalence.

One can also keep track of extra coefficients in a larger category `K`
(when the map `A → K` is `ArrowCofinal`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
namespace Law

open ActionA

variable {C A K D : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    [Tensor K] [Abel K] [Measured K]

structure IsEnvelope {S : ActionA C A} (L : TLaw C A)
    [Abel D] [Measured D] {T : ActionA D A}
    (i : ModFun S T) : Prop where
  generated : i.toAF.Generates
  measured : T.IsMeasured
  realizable : T.IsRealizable
  pull : T.law.pull i = L
  rk {X Y : C} (f : Mor X Y) : (len D).rk (i.map f) = L.rk f
  mass (X : C) : len D (i X) = L.mass X

class EnvelopeAPI : Prop where
  mk_envelope {C A K : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
      [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
      {S : ActionA C K} {j : TFun A K} {L : TLaw C A} :
    Compatible (S.restrict j) L → j.ArrowCofinal →
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (T : ActionA D K) (i : ModFun S T),
      IsEnvelope L (i.restrict j) ∧ T.IsMeasured ∧ (S.Coherent → T.Coherent)
  measured {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
      [Abel C] [Measured C] {S : ActionA C A} : S.IsRealizable → S.IsMeasured

variable [TensorMeasured A] [TensorMeasured K] [EnvelopeAPI]

namespace Compatible

theorem envelopeRestrict {S : ActionA C K} {j : TFun A K} {L : TLaw C A}
    (h : Compatible (S.restrict j) L) (hj : j.ArrowCofinal) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (T : ActionA D K) (i : ModFun S T),
      IsEnvelope L (i.restrict j) ∧ T.IsMeasured ∧ (S.Coherent → T.Coherent) :=
  EnvelopeAPI.mk_envelope h hj

theorem envelope {S : ActionA C A} {L : TLaw C A}
    (h : Compatible S L) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (T : ActionA D A) (i : ModFun S T),
      IsEnvelope L i ∧ (S.Coherent → T.Coherent) := by
  have h' : Compatible (S.restrict (TFun.id A)) L := ⟨h.realizable, h.balanced⟩
  obtain ⟨D, a, b, T, i, w, m, c⟩ := h'.envelopeRestrict (TFun.arrowCofinal_id A)
  exact ⟨D, a, b, T, i, ⟨w.generated, m, w.realizable, w.pull, w.rk, w.mass⟩, c⟩

end Compatible

theorem _root_.OAI.NumberTheory.Langlands.ActionA.IsRealizable.measured [Abel C] [Measured C] {S : ActionA C A}
    (h : S.IsRealizable) : S.IsMeasured :=
  EnvelopeAPI.measured h

end Law
end OAI.NumberTheory.Langlands
