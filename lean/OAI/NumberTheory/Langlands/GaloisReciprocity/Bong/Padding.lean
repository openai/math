module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Near
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FRep.GeomRes
public import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.Frobenius

/-! # Two ways to get weight-zero inputs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open FRep

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    {p : ℕ} [Fact p.Prime] [PeriodRings] [GeoAPI] (ι : QpBar p ≃+* ℂ)

lemma ok_one :
    Packet.Ok ⟨F, 1, ι⟩ :=
  ⟨geometric_one, hasWeight_one, by simp⟩

lemma ok_of_ind (X : FRep (QpBar p) (AbsGal L)) (hd : 0 < X.dim) (e : ClosureHom F L)
    (h : Packet.Ok ⟨F, X.galInd e, ι⟩) :
    Packet.Ok ⟨L, X, ι⟩ := by
  have i : X.Embeds ((X.galInd e).galRes e) :=
    X.embeds_ind_comp (e.injective_galMap e.finite)
  exact ⟨(h.1.galRes e).of_embeds i,
    (h.2.1.galRes h.1.finitelyRamified e).of_embeds i, hd⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

