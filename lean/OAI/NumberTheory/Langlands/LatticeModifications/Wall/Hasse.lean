module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Louver
public import OAI.NumberTheory.Langlands.AG.GD.Flammable
public import OAI.NumberTheory.Langlands.LatticeModifications.WardenKiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand

/-!
# Criterion for the OpenWall test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Rain Filter Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Clasp

variable (c : Clasp S) (X : A.Rig) (e : (X.O.level : ℕ∞) ≤ c.l)
    (s : Set X.farm.special.space.Pt)

abbrev grate := (c.hearth X e).gd.red (ptMap (c.leave X e) ⁻¹' s)

abbrev pane := ((c.hearth X e).space.red (ptMap (c.leave X e) ⁻¹' s)).ι

abbrev grateMap :=
  Crystal.restrict (c.leaveMap X e) (Set.mapsTo_preimage (ptMap (c.leave X e)) s)

/-- Test at exact basic slots, on the selected union, in every clamped chart
(retaining the partial marking). See `Flammable`. -/
def Passes (B : Set R.I) (L : EPicR (X.farm.special.gd.red s)) : Prop :=
  ∀ δ y, ptMap (c.pane X e s) y ∈ c.key X e B δ →
    (c.grate X e s).Flammable (ptMap (c.pane X e s) ⁻¹' c.home X e δ)
      (EPicR.pull (c.grateMap X e s) L) y

end Clasp

namespace Ordnance.Rig

open LinearAlgebra.Langlands

/-- A version of Hasse wall criterion sufficient for the pressure hypothesis.
Some sufficiently fine finite-stage partial markings (`brooch`); on each pass
a Hasse-section test. See `Clasp.Passes`. In particular no ampleness needed. -/
def HasFuel (X : A.Rig) (s : Set X.farm.special.space.Pt)
    (L : EPicR (X.farm.special.gd.red s)) : Prop :=
  RealCoeff.Rational L ∧ ∀ B : Set R.I, ∃ (a : ℕ) (q : Eon) (h : q.Valid (S.arrow B) a)
    (e : (X.O.level : ℕ∞) ≤ q.l),
    h.brooch.Tempered X e B ∧ h.brooch.Passes X e s B L

variable {X : A.Rig} {s : Set X.farm.special.space.Pt} {L : EPicR (X.farm.special.gd.red s)}

lemma Temperate.hasFuel (t : X.Temperate) (r : RealCoeff.Rational L)
    (pass : ∀ B : Set R.I, ∃ᶠ a in atTop, ∃ᶠ q in Eon.high,
      ∀ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l),
        h.brooch.Tempered X e B → h.brooch.Passes X e s B L) :
    X.HasFuel s L := by
  refine ⟨r,fun B => ?_⟩
  obtain ⟨a,p,w⟩ := ((pass B).and_eventually (t B)).exists
  obtain ⟨q,f,h,e,u⟩ := (p.and_eventually w).exists
  exact ⟨a,q,h,e,u,f h e u⟩

abbrev onDistrict (X : A.Rig) (s : Set X.farm.special.space.Pt) :=
  EPicR.pull (X.farm.special.gd.redMap s)

lemma HasFuel.catches [ChartedAPI R.k] (p : X.HasFuel s L)
    (hs : X.farm.special.gd.Stable s) (c : IsClosed s)
    (b : (X.farm.special.gd.red s).TileBase)
    {J} (r : RealCoeff.Rational J)
    (d : (X.farm.special.gd.red s).Tile (X.onDistrict s J - L)) :
    X.Catches s J := by
  refine ⟨r,fun B => ?_⟩
  obtain ⟨a,q,h,e,t,z⟩ := p.2 B
  refine ⟨_,e,t.chart,t.firm,fun δ y m i => ?_⟩
  have n := hs.preimage (h.brooch.leaveMap X e)
  have k := c.preimage (continuous_ptMap (h.brooch.leave X e))
  have l := (t.taut.isOpen_home δ).isLocallyClosed
  obtain ⟨u,rfl⟩ := (range_red (ptMap (h.brooch.leave X e) ⁻¹' s)).symm.subset i
  apply LitOn.of_red (t.fresh.tileBase t.charted) n k l
  rw [←Crystal.pull_restrict _ (Set.mapsTo_preimage _ _)]
  change (h.brooch.grate ..).LitOn _ (EPicR.pull (h.brooch.grateMap ..) (X.onDistrict _ J)) u
  rw [←add_sub_cancel L (X.onDistrict s J),map_add]
  refine ((z δ u m).lit (t.fresh.red t.charted n k.isLocallyClosed) (t.charted.red k.isLocallyClosed)
    (l.preimage (continuous_ptMap _)) ((t.taut.stable_home δ).preimage (redMap ..))).add ?_
  exact (d.lit b).pull _ fun _ hy => (mapsTo_hull (h.brooch.grateMap ..)
    (by simp)) hy.2

open RealCoeff

private lemma dense_rat {M : Type*} [AddCommGroup M]
    (P : RealCoeff M → Prop)
    (o : ∀ f : ℝ → RealCoeff M, Pattern f → IsOpen {t | P (f t)})
    (x) (h : P x) : ∃ y, Rational y ∧ P y := by
  induction x using RealCoeff.inductionOn generalizing P with
  | of' x => exact ⟨_,rational_of x,h⟩
  | add x y i j =>
    obtain ⟨u,r,e⟩ := i (P <| · + y) (fun f p => o _ (p.add (.const y))) h
    obtain ⟨v,s,d⟩ := j (P <| u + ·) (fun f p => o _ ((Pattern.const u).add p)) e
    exact ⟨_,r.add s,d⟩
  | smul a x i =>
    obtain ⟨u,r,e⟩ := i (P <| a • ·) (fun f p => o _ (p.smul continuous_const)) h
    obtain ⟨q,d⟩ := Rat.denseRange_cast.exists_mem_open
      (o _ ((Pattern.const u).smul continuous_id')) ⟨a,e⟩
    exact ⟨_,r.smul q,(Rat.cast_smul_eq_qsmul ℝ q u ▸ show P ((q:ℝ) • u) from d)⟩

private lemma between {M : Type*} [AddCommGroup M]
    {C : PointedCone ℝ (RealCoeff M)} {a b}
    (p : b - a ∈ C.algInterior) :
    ∃ y, Rational y ∧ (y - a ∈ C.algInterior ∧ b - y ∈ C.algInterior) := by
  let z := (1/2:ℝ) • (b - a)
  have h : z ∈ C.algInterior := C.algInterior.smul_mem (by norm_num) p
  refine dense_rat _ (fun f t =>
    ((t.sub (.const a)).isOpen_algInterior C).inter
      (((Pattern.const b).sub t).isOpen_algInterior C)) (z + a)
    ⟨by simpa, ?_⟩
  rw [show b - (z + a) = z by unfold z; module]
  exact h

/-- Closed envelope in which the criterion still works. -/
def HasAir (X : A.Rig) (s : Set X.farm.special.space.Pt)
    (L : EPicR (X.farm.special.gd.red s)) : Prop :=
  ∀ y, y - L ∈ (X.farm.special.gd.red s).positive →
    ∃ z, X.HasFuel s z ∧ y - z ∈ (X.farm.special.gd.red s).positive

lemma HasFuel.air (p : X.HasFuel s L) : X.HasAir s L :=
  fun _ h => ⟨_,p,h⟩

lemma hasAir_closed {E : Type*} [TopologicalSpace E]
    {f : E → EPicR (X.farm.special.gd.red s)} (p : Pattern f) :
    IsClosed {x | X.HasAir s (f x)} := by
  rw [←closure_subset_iff_isClosed]
  intro x hx y hy
  obtain ⟨_,h,m⟩ := mem_closure_iff.mp hx _
    (((Pattern.const y).sub p).isOpen_algInterior _) hy
  exact m y h

def Smolders (X : A.Rig) (s : Set X.farm.special.space.Pt)
    (J : EPicR X.farm.special.gd) : Prop :=
  ∀ K, K - J ∈ X.farm.special.gd.positive →
    ∀ᶠ Y in atTop, ∀ (a : X.Arrow Y) y, ptMap a.transplant.sp y ∈ s →
      EPicR.pull a.transplant.map K ∈ Y.farm.special.gd.weakAt y

variable {J : EPicR X.farm.special.gd}

lemma smolders [ChartDimAPI R.k] [TileAPI R.k] [CourtyardAPI R.k] [ScreenAPI R]
    (g : A.Armed)
    (hs : X.farm.special.gd.Stable s) (c : IsClosed s)
    (h : X.HasAir s (X.onDistrict s J)) : X.Smolders s J := by
  intro K p
  have d := g.policy.day X
  have b := d.airy.tileBase d.chart
  have w := b.red hs c.isLocallyClosed
  obtain ⟨v,r,pos,pos'⟩ := between p
  have e : X.onDistrict s (v - J) ∈ (X.farm.special.gd.red s).positive :=
    d.tiled.positive_red b hs c pos
  rw [map_sub] at e
  obtain ⟨z,f,q⟩ := h _ e
  have k := f.catches hs c w r
    ((d.tiled.red b hs c).tile w ((r.map (EPic.pull _)).sub f.1) q)
  filter_upwards [k.bakes g] with Y m a y hy
  rw [←sub_add_cancel K v,map_add]
  exact add_mem (fun b _ => weak_pull a.transplant.map (positive_weak pos') b) (m a y hy)

lemma Smolders.cover {ι : Type*} [Finite ι] {t : ι → Set X.farm.special.space.Pt}
    (i : s ⊆ ⋃ j, t j) (h : ∀ j, X.Smolders (t j) J) : X.Smolders s J := by
  intro K p
  filter_upwards [eventually_all.mpr (fun j => h j K p)] with Y m a y hy
  obtain ⟨j,e⟩ := Set.mem_iUnion.mp (i hy)
  exact m j a y e

open PressureRoots

lemma existsPositive (X : A.Rig) (g : A.Armed) : ∃ J, J ∈ X.farm.special.gd.positive := by
  obtain ⟨_,w⟩ := S.hasWidth
  obtain ⟨_,_,m⟩ := g.access X
  obtain ⟨_,_,n⟩ := m w
  exact ⟨_,n⟩

lemma Smolders.openWall (g : A.Armed) (p : X.Smolders s J) (d) (zone : X.zone d ⊆ s) :
    OpenWall X d J := by
  have : Nonempty A.Rig := ⟨X⟩
  have : IsDirectedOrder A.Rig := ⟨g.upper⟩
  obtain ⟨r,n⟩ := existsPositive X g
  refine .approx _ (positive_weak n) (fun ε he => ?_)
  obtain ⟨Y,h,⟨a⟩⟩ := ((p (J + ε • r)
    (by rw [add_sub_cancel_left]; exact ConvexCone.smul_mem _ he n)).and
    (eventually_ge_atTop X)).exists
  exact .pull a (.seen <| tested_iff.mpr fun y hy => h a y (zone (zone_pull a hy)))

lemma Smolders.admissible (g : A.Armed) (p : X.Smolders Set.univ J) : Admissible X J :=
  p.openWall g _ (Set.subset_univ _)

structure FuelLaw (X : A.Rig) : Prop where
  temperate : X.Temperate
  burn {s : _} {J : _} : X.farm.special.gd.Stable s → IsClosed s →
    X.HasAir s (X.onDistrict s J) → X.Smolders s J

theorem fuelLaw [ChartDimAPI R.k] [TileAPI R.k] [CourtyardAPI R.k] [ScreenAPI R]
    [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]
    (b : Rainbows S)
    (chart : ∀ {B a} {q : Eon} (h : q.Valid (S.arrow B) a), Charted h.sign)
    (g : A.Armed) : X.FuelLaw :=
  ⟨b.temperate X chart g,smolders g⟩

end Ordnance.Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
