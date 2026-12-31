module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Crown
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Manifest.Captain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.FlareAPI.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mooring
public import OAI.NumberTheory.Langlands.AG.ChowDescent
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.GyreKernel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos.Homeport
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.GalaInk
import OAI.NumberTheory.Langlands.BatanLaw

/-! # Moonrise: polygon center assembly -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChernAPI R.k] [Good (pt R.k)] [CycleAPI R.k] [FlatAPI R.k] [ProjChowAPI R.k]
  [ChowModelAPI R.k] [ChowPointAPI R.k] [EulerAPI R.k] [CarrierAPI R.k] [DescentAPI R.k]
  [OpDetectAPI R.k]
  [ChartChow R.k] [Grass.API] [AmpleAPI] [ChartedAPI R.k] [ProperDescent R.k]
  [EQC.BudgetGraphAPI R.k R.p]
  [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  [chain.BrickMass R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] [TileOrientationLaws R.p R.k R.n R.E]
  [Mosaic.LoomFrillLaw R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E]
  [WeftSelfPair R.p R.k R.n R.E] [Mosaic.MossLaw R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [Mosaic.DecorateLaw R.p R.k R.n R.E]
  [TrimOrientLaws R]
  [ArenaLaws R] [ReelBase R] [ReelLegend R]
  [FlareAPI R] [CourtyardAPI R.k]

theorem moonrise
    (fluor : ∀ {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n},
      L.Radiant → L.Glimmer)
    (moor : ∀ {S : Shape R} (c : S.Center),
      ∃ n, ∀ {l : ℕ}, n ≤ l → ∀ (h : S.Fits 1 l), c.Mooring h) :
    RadiumAPI R := by
  constructor
  intro S c ℓ₀
  have : FruitLaw R := fruitLaw
  have := S.neat
  obtain ⟨B,hB⟩ := S.exists_ink c.rankOne
  have d := c.gyreKernel
  obtain ⟨p⟩ := c.trimCrest
  have a := c.harbor (c.a.tile_closed ..)
  have z := (c.cometGyre d).results.1
  let r := fleetRig c.trade
  let q := wharfRig c.trade
  apply crown ((flagship r p).riding a) (c.gala_ink hB) z
  intro T n clip
  obtain ⟨l₀,u⟩ := moor c
  obtain ⟨L,h,I,ι,fin,ht,tell,⟨g⟩,t,⟨day⟩⟩ := FlareAPI.spark c (max ℓ₀ l₀) T n clip
  obtain ⟨ht,hu⟩ := max_le_iff.mp ht
  let v := g.manifest c.trade t
  exact ⟨L,ht,tell,g.bank (u hu h),
    ⟨v.gilt r q p a d (g.full c.trade t).some day⟩, fluor (v.radiant q d z)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
