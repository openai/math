module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Salinity
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Stable.Invariance
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ticket

/-! Geometry of degree calibration over one isolated pixel -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
open AG Space Wall _root_.CategoryTheory MeasureTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} {Y : Special O}

private lemma same_vol [R.Valid]
    {x y : RootPt Y R.home} {j} (h : j ∈ x.dest y) :
    R.Haar.real x.stabilizer = R.Haar.real y.stabilizer := by
  have e : x.dest y = (· * j⁻¹) ⁻¹' (y.stabilizer : Set R.JAll) := by
    ext k
    change k ∈ x.dest y ↔ k * j⁻¹ ∈ y.dest y
    refine ⟨RootPt.dest_mul (RootPt.dest_inv h), fun hk => ?_⟩
    simpa using RootPt.dest_mul h hk
  rw [measureReal_def, measureReal_def,
    ← measure_preimage_mul R.Haar j⁻¹, ← RootPt.dest_coset h, e, measure_preimage_mul_right]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

/-- Isolated pixel geometry at a proper stage. -/
@[expose] public def Armada (S : Shape R) : Prop :=
  ∀ {O : Layer S} [NeZero O.level] {D : Setting R}
    (r : Reading D O) {Y : Special O} {p : Y.gd.Pixel}, Cell p →
    O.Valid → Cup.Stage O.spAct.gd p.gd (p.inc ≫ Y.map) → Island r p

public lemma armada [R.Valid] [ChartDimAPI R.k] [S.BedAPI] [S.CrossingLaw]
    [WeightAtlasAPI R] [S.OrbitLaw]
    (d : Fid.Diviner S)
    (st : Fid.Stable S) :
    Armada S := by
  intro O _ D r Y p c ho hg
  obtain ⟨P,e,-⟩ := S.action_cart (c.cart.trans Y.equivariant_base.actor_cart)
  have cal := d c.charted c.dim c.irred P e
  refine ⟨cal, ?_, ?_, ?_, ?_⟩
  · rw [Special.base, ← Category.assoc]
    exact st.screen ho hg c.dim c.irred
  · intro x
    have hs := ticket_compact x
    exact ⟨hs, ENNReal.toReal_pos
      (hs.2.measure_pos _ ⟨_,x.stabilizer.one_mem⟩).ne' hs.1.measure_lt_top.ne⟩
  · intro x y hx hy
    obtain ⟨j,hj⟩ := c.dest x y hx hy
    refine ⟨same_vol hj, j, ?_⟩
    obtain ⟨a,h,ha⟩ := hj
    refine ⟨a,h,ha, ?_⟩
    rw [← y.event_act r a h, ← ha]
    ext
    exact x.mem_event_smul ..
  · obtain ⟨x,hx⟩ := c.root
    exact ⟨x, c.root_lift x hx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
