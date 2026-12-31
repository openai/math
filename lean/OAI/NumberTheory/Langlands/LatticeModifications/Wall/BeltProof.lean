module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clime
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Transmission

/-! Ordinary ledger. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartedAPI R.k] [GD.TileAPI R.k] [BrookeAPI R]
  {S : Shape R} [S.RateAPI] [S.WeightLaw] [ClimeAPI S]
  {A : Ordnance S}
  [S.BareAPI]

private lemma forge (h : A.Armed) (rank : S.RankOne)
    (s : ∀ l, A.floor ≤ l → S.Socket l) : A.Forge := by
  have v (X : A.Rig) := X.nice.toValid.skiff_valid (h.high.trans X.high) (h.fertile X)
  have m {ν} (hν : A.D.Balanced ν) (X : A.Rig) := (v X).minted X.r hν
  refine ⟨⟨?_,?_,fun X => (v X).follows X.r⟩,h.high,v,m⟩
  · intro ν hν
    refine ⟨fun i => (m hν i).toHonest, fun i => (m hν i).dim, ?_⟩
    rintro X Y _ ⟨a,rfl⟩
    exact (v X).preserves_rate (v Y) a.farmMap a.map.over rfl a.unit a.reads hν _
  · intro ν hν X w
    have i := s _ X.high
    rw [← BareAPI.cup i.fits rank i.tiled,← X.M.readout.pull_hrz i.fits.le w]
    exact (v X).nominal_rate (Payload.bare.valid_here ..) X.M.readout _
      (i.tiled.mem_port i.base _) X.r hν

public lemma hingeAPI [S.BedAPI] [ArmAPI R] (a : ArborLaw) : S.HingeAPI where
  forge rank := by
    filter_upwards [ArmAPI.armed S,S.socket a] with A h s using forge h rank s

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
