module

public import OAI.NumberTheory.Langlands.LatticeModifications.Landmark
public import OAI.NumberTheory.Langlands.AG.Op.CalibrationTest
public import OAI.NumberTheory.Langlands.AG.ChartEtale
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels

/-! Comparing the marker orientation through landmarks. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : X ⟶ marked p k σ w} {y : pt k ⟶ X}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)


include r hf in
lemma stand_exists (y : pt k ⟶ X) : Nonempty (pt k ⟶ stand t l f y) := by
  let d := (taut t l f).app (y.app (A := baseAlg k) ())
  let v := (((origin ..).app d), latSpace.std p n E (baseAlg k))
  obtain ⟨j,hj⟩ := (ends_zarSurj (l := ⊤) v).localRing
  erw [Space.map_id] at hj
  let z := move r hf le_top j d (congrArg Prod.fst hj)
  have hz : (portal ..).app z = (prod.lift y (latSpace.stdHom ..)).app () := by
    refine Prod.ext rfl ?_
    have := congrArg Prod.snd hj
    exact this
  exact ⟨(ptIso k).hom ≫ ofPoint ⟨(z,()),hz⟩⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
    [LocalDegreeAPI k]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
    [LandmarkLaw p k n E]
    [CycleAPI k] [ChowPointAPI k] [IsAlgClosed k] [OpDetectAPI k]


/-- A chart test on a standard fiber. -/
def Glow (b : Op (portal t l f)) (d : pt k ⟶ stand t l f y) : Prop :=
  ∃ (Y : Space k) (β : Op Y.toPt) (n : ℤ) (j : stand t l f y ⟶ Y) (c : Op j),
    β.Strong n ∧ c.CleanAt d ∧
    β.thenAs c (end_pt j) = b.base (pb.isPullback ..) ∧
    ChartAt (landmark r hf d ≫ j) (teich.origin ..) (teich.orient ..) β

lemma orient_compare [Good (teich p k n E l)]
    {b : Op (portal t l f)} (hb : b.HasDegree (-jetDim n E l : ℤ))
    (h : ∀ y (d : pt k ⟶ stand t l f y), Glow r hf b d) :
    b = orient t l f := by
  have a := MarkerOrientationLaws.calibrated r hf
  refine a.test hb (latSpace.stdHom ..) ?_
  intro y c e
  obtain ⟨d⟩ := stand_exists r hf y
  obtain ⟨Y,β,m,j,z,s,w,g,chart⟩ := h y d
  have := s.rep (.id_horiz _)
  have := a.rep (pb.isPullback _ (prod.lift y (latSpace.stdHom ..)))
  have l := LandmarkLaw.chart r hf d
  rw [l.follow s, origin_landmark] at chart
  exact chart.scalar s w (g.trans e)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
