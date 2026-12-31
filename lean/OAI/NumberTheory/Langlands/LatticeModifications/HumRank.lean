module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hum
public import OAI.NumberTheory.Langlands.TFun.Coeff
import OAI.NumberTheory.Langlands.Active.Rote.Pre
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.OcarinaRank

/-!
# Rank years hum
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Year.Hum

variable [Law.PortCriterion]
  {N M K : Ac.{0}} [Tensor N] [Tensor M] [Tensor K]
  [Abel N] [Abel M] [Measured N] [Measured M] [TensorMeasured N]
  {Q : Script} {x : Year K Q} {k : TFun M K} {t : TFun N M}

theorem pre (h : x.Hum k) (sc : t.Scales 1) (ext : t.External) : x.Hum (t.seq k) :=
  ⟨fun a => (h.rank (t a)).trans (sc.len_eq _), h.rote.pre ext⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Year.Hum

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}]
  [Abel B.N.op] [Measured B.N.op] [TensorMeasured B.N.op]

theorem hum_look [Law.PortCriterion]
    (h : Hallway M g) (d : RankDress X.op M)
    (sc : d.m.wire.Scales 1) (ext : d.m.wire.External) :
    (h.year (h.look d)).Hum (.id _) :=
  ⟨fun a => (d.expand_rank a).trans (sc.len_eq a), d.wears (.id _) ext⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
