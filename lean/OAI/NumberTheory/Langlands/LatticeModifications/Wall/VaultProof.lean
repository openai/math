module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SolidCrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Peak
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Transmission

/-! Peak ledger. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartedAPI R.k] [GD.TileAPI R.k] [BrookeAPI R]
  {S : Shape R} [S.RateAPI] [S.WeightLaw] [ClimeAPI S]
  {A : Ordnance S}
  [VistaAPI S] [LoftAPI S] [S.PeakAPI] [S.PeakPayloadAPI]

private lemma vetted (rank : S.RankOne) (pos : ∀ j, 0 < S.panelDim j)
    (s : ∀ l, A.floor ≤ l → S.Socket l)
    {f : Fan S} {F : A.Fort f} (h : F.Solid) : F.Vetted := by
  have v (i) : (F.X i).skiff.Valid :=
    ⟨(F.X i).sound.layer, h.high.trans (F.X i).high,PeakPayloadAPI.valid _,rfl,
      (F.X i).P.sil.cart,(F.X i).sound.proper,(F.X i).sound.iso,
      by simpa only [two_mul] using h.fertile i⟩
  have m {ν} (hν : A.D.Balanced ν) (i) := (v i).minted (F.X i).r hν
  refine ⟨⟨?_,fun i => (v i).follows _,?_⟩,h,v,m⟩
  · intro ν hν
    refine ⟨fun i => (m hν i).toHonest,fun i => (m hν i).dim.trans (two_mul _).symm, ?_⟩
    rintro i j _ ⟨a,rfl⟩
    exact (v i).preserves_rate (v j) a.phi a.over a.dir a.unit a.reads hν _
  · intro ν hν i _ _ c e hd w j hj
    obtain ⟨K,hk,p⟩ := PeakAPI.calibrated f
    obtain ⟨a,ha⟩ := hk.readout (F.X i) (h.dorsal i)
    have t := s _ (F.X i).high
    obtain ⟨tt,bb⟩ := hk.tile (S.forgetMap t.fits.le) t.tiled t.base
    rw [← p t.fits rank pos t.tiled c e hd w hj, ← ha,← a.pull_hrz t.fits.le w,← map_smul,← map_add]
    exact (v i).nominal_rate (Fan.Glider.pier_valid ..) a _ (tt.mem_port bb _) _ hν

public lemma vaultAPI [S.BedAPI] (a : ArborLaw) : S.VaultAPI where
  vetted rank pos := by
    filter_upwards [S.socket a] with A s _ _ h using vetted rank pos s h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
