module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Peak
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SectorPeak
public import OAI.NumberTheory.Langlands.Pontoon
import OAI.NumberTheory.Langlands.LatticeModifications.BatanContact
import OAI.NumberTheory.Langlands.AG.RA.Real

/-!
# Sector peak specializes to the bare peak
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open AG AG.Space GD _root_.CategoryTheory

open Shape Vol

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E] [ChernAPI R.k]
variable {l : ℕ} [NeZero l]

namespace Shape.Basin

/-- Segre correction to the peak return. -/
def spire {h : S.Fits 1 l} (D : Basin h) (f : Fan S) (j : ℝ) : ℝ :=
  RA.area S.arenaOrient
    (RA.integral D.α (seriesCap S.dim D.d D.b ((D.B.eaves f).map (RA.pull D.t).toRingHom) j))

end Shape.Basin

namespace Fan.Glider

variable {f : Fan S} (K : f.Glider)

abbrev pontoon : S.Pontoon where
  payload := f.payload
  rudder := K.rudder

def Ripe : Prop :=
  ∀ (_ : ∀ i, 0 < S.panelDim i) {l : ℕ} [NeZero l] {h : S.Fits 1 l} (D : Basin h)
    {j : ℝ} (_ : 0 ≤ j),
    D.Return K.pontoon (j • K.height) (D.spire f j)

lemma bill_eq {h : S.Fits 1 l} (D : Basin h) (j : ℝ) :
    D.bill K.pontoon (j • K.height) =
      linePull (K.sky D.low).map D.price + j • K.tip D.low := by
  rw [Basin.bill, map_smul]
  rfl

variable {K}

lemma SectorPeak.ripe (k : K.SectorPeak) : K.Ripe := by
  intro pos l _ h D j hj n hn
  rw [bill_eq]
  exact k.cup h pos D.sq D.s D.cz D.hd D.ht D.cF D.cP D.U D.e D.x D.b D.hb D.α D.ha
    D.hn D.y D.hy hn D.B hj


lemma Ripe.sector (k : K.Ripe) : K.SectorPeak := by
  constructor
  intro l _ h pos Z X Y t w g sq u p s cz d hd ht G H F P cF cP U e x b hb α ha
    n hn y hy n' hn' B j hj
  let D : Basin h :=
    ⟨B, Z, X, Y, t, w, g, sq, u, p, s, cz, d, hd, ht, G, H, F, P, cF, cP, U, e, x, b, hb,
      α, ha, n, hn, y, hy⟩
  have r := k pos D hj hn'
  rw [bill_eq] at r
  exact r

end Fan.Glider

variable [ChartedAPI R.k] [S.Veranda] [ChartChowAPI R.k] [PierAPI R]

lemma Shape.Batan.spire (B : S.Batan) (h : S.Fits 1 l) (f : Fan S)
    {Leg : Type} [Fintype Leg] (c : ClockData Leg) (e : c.Panel ≃ S.Panel)
    (hd : ∀ i, c.dim i = S.panelDim (e i))
    (w) (j : ℝ) :
    (B.basin h w).spire f j = c.contact (f.speed ∘ e) (S.signed w ∘ e) j := by
  have q := B.seriesCap c e hd (S.signed w) f.speed j
  rw [show (∑ i : S.Panel, (S.profile i.1).panelDim i.2) = S.dim from S.sum_panelDim] at q
  have id : (RA.pull (B.basin h w).t).toRingHom = RingHom.id (RA S.arena) := by
    change (RA.pull (𝟙 S.arena)).toRingHom = _
    rw [RA.pull_id]
    rfl
  rw [Basin.spire, id, PowerSeries.map_id]
  exact (congrArg (RA.area _) (RA.integral_unit _)).trans q

variable [TileAPI R.k] [S.BatanLaw] [S.PeakPayloadAPI]

lemma Fan.Glider.Ripe.calibrated {f : Fan S} {K : f.Glider}
    (k : K.Ripe) (v : K.Valid) : K.Calibrated := by
  intro l h ho pos t Leg _ c e hd w j hj
  have : NeZero l := ⟨by exact_mod_cast h.right_pos.ne'⟩
  obtain ⟨B⟩ := BatanLaw.exists_batan ho
  have q := (k pos (B.basin h w) hj).nominal (PeakPayloadAPI.valid f) v.tile t
  rw [map_smul, B.spire h f c e hd] at q
  exact q

lemma Shape.peakAPI [S.SectorPeakAPI] : S.PeakAPI where
  calibrated f := by
    obtain ⟨K, v, k⟩ := SectorPeakAPI.sector f
    exact ⟨K, v, k.ripe.calibrated v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
