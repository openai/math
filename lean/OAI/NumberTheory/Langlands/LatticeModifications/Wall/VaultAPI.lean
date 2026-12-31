module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Fort.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.PeakBody.PeakSkiff

/-! Peak stage ledger. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape Filter

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {A : Ordnance S} {f : Fan S}

namespace Ordnance.Fort

def vault (F : A.Fort f) (ν : A.D.Trace) : F.bunker.Ledger where
  crop i := (F.X i).skiff.revenue ((F.X i).r.rate ν)

structure Vetted (F : A.Fort f) : Prop extends F.Vault F.vault where
  solid : F.Solid
  skiff (i) : (F.X i).skiff.Valid
  minted {ν} : A.D.Balanced ν → ∀ i,
    ((F.vault ν).crop i).Minted (S.dim+S.dim) (F.X i).skiff.current ((F.X i).r.rate ν)

end Ordnance.Fort

class Shape.VaultAPI (S : Shape R) : Prop where
  vetted : S.RankOne → (∀ j : S.Panel, 0 < S.panelDim j) →
    ∀ᶠ A in S.ordHigh, ∀ {f} (F : A.Fort f), F.Solid → F.Vetted

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
