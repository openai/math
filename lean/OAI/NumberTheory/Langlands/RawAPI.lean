module

public import OAI.NumberTheory.Langlands.WD.Root
public import OAI.ArithmeticGeometry.Langlands.PlusSt.RawFrame
public import OAI.NumberTheory.Langlands.FRep.LocalHT

/-!
# Comparison with prescribed Frobenius

Positive effective frame with period coordinates labelled by a basis
of the WD space. As in con:periodroot etc. in P7.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Module PlusSt LocalWeil WeilDegree

class LocalWDRawAPI [PeriodRings] [LocalWDData] [FF.Theory] : Prop where
  localWD_rawFrame {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι (QpBar p) X) (d : Basis ι (QpBar p) X.localWD)
    (w : ℕ) (ht : ∀ τ i, i ∈ X.localHT τ → i ∈ Set.Icc 0 (w : ℤ))
    (j : ClosureHom ℚ_[p] K) (hj : Isometry j.base)
    (σ : LocalWeil K) (hσ : 0 < deg σ) (F : Matrix ι ι (QpBar p))
    (hpw : F ^ (absResDegree K * (deg σ).toNat) =
      LinearMap.toMatrix d d (X.localWD.r.ρ σ))
    (hrel : F * LinearMap.toMatrix d d X.localWD.N =
      (p : QpBar p) • (LinearMap.toMatrix d d X.localWD.N * F)) :
    ∃ H : OpenSubgroup (AbsGal K), toGalois K σ ∈ H ∧
      Nonempty (RawFrame w F (LinearMap.toMatrix d d X.localWD.N)
        (fun g : H => j.galMap g) (fun g => LinearMap.toMatrix b b (X.ρ g)))

namespace FRep.LocalGeometric

export LocalWDRawAPI (localWD_rawFrame)

end FRep.LocalGeometric
end OAI.NumberTheory.Langlands
