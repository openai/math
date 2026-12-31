module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Filter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Free

/-!
# Illumination

Reading on the two cloak wings gives the glimpse, by the rectangle
test. Rectangles are sought for the projection to traffic. This is
enough since traffic is acyclic. From there both palette and sunny
projections also become rectangular, hence pose calculations apply.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Radiant
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {q : Eon} {r : ℕ}
open Mint Node
variable [ReelBase R]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E] [ReelLegend R]
variable [ChernAPI R.k]
  [CycleAPI R.k] [ChowModelAPI R.k] [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
  [FlatAPI R.k] [AffineEtaleAPI R.k]
  [MarkerProper R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [JetAcyclic R.p R.k R.n R.E]
variable [TrayAPI R.p R.k R.n R.E]
  [PostmarkAPI R.p R.k R.n R.E] [Pristine R.p R.k R.n R.E]
  [ReelTap R] [ReelTrim R]
variable [Zariski S.auxiliary] [S.PaneLaw]
variable {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n}
variable (F : L.Radiant)

attribute [local instance] eAPI
include F

lemma see (h : q.Valid S r) (k : L.level ≤ q.l) :
    L.Sight h k (fun z x p => c.a.Answer z x (c.inkLeg p)) := by
  refine ⟨F.sensor h k, ?_⟩
  intro z x p i _ ans hp e
  let b := F.sensor h k
  refine Paint.of_rect (b.stable z) (b.clopen z)
    ((Set.subset_iUnion b.zone z).trans_eq b.union) (Pose.tensor_hom c p e hp)
    ((L.Qview h k).map.trans (h.roadMap c)) (S.free_traffic _) ?_
  intro X t s u v a r M prices
  obtain ⟨W⟩ := h.ride c (t.post (L.Qview h k).map) r
  erw [(L.cloak.Q.view_strict h c.i k Unit).pull_eq, EO.Profile.act_pull,
    W.title, W.P.read_answer p z ans (F.hit h k t W v),
    W.P.enamel_tensor p e (W.ice prices)]
  exact mul_comm ..

variable [Mosaic.DecorateLaw R.p R.k R.n R.E]
  [TotalChowAPI R.k] [EulerOnAPI R.k]

lemma show_center (h : q.Valid S 0) (k : L.level ≤ q.l)
    (z : Postmark R.p R.k R.n R.σ 0) :
    L.Exhibit h k (c.inkScroll z) := by
  let b := F.sensor h k
  obtain ⟨B⟩ := L.bisect h k b
  have zone : b.zone z = (L.Qnode h k).cap := by
    rw [← b.union]
    exact (Set.subset_iUnion ..).antisymm
      (Set.iUnion_subset fun w => by rw [Postmark.zero_eq w z])
  refine ⟨B, ?_⟩
  intro p e i hp
  obtain ⟨norm,hom,low⟩ := Pose.exhibit_hom c p e i hp
  constructor
  · refine Paint.of_rect (L.Qnode h k).stable b.cap Set.Subset.rfl norm
      ((L.Qview h k).map.trans (h.roadMap c)) (S.free_traffic _) ?_
    intro X t s u v a r M prices
    obtain ⟨W⟩ := h.ride c (t.post (L.Qview h k).map) r
    rw [← zone] at v
    erw [(L.cloak.Q.view_strict h c.i k Unit).pull_eq, EO.Profile.act_pull,
      W.title, W.P.enamel_cape p e (W.ice prices)]
    exact congrArg (_ * ·) (W.P.read_fixed p z F.bearing (F.hit h k t W v))
  · exact Print.off b.cap B.quirky_subset hom low
  · refine Print.of_rect B.sunny_subset hom low B.stable B.closed B.avoids
      ((L.Sview h k).map.trans (h.roadMap c)) (S.free_traffic _) ?_
    intro X t s u v a r M prices d sees
    obtain ⟨W⟩ := h.ride c (t.post (L.Sview h k).map) r
    have : Zariski (S.uTrim 1) := (S.free_traffic 1).obj
    obtain ⟨f,square,df⟩ := F.penetrate t W (B.sees t v sees)
    have ice : W.P.Ice (M ∘ some) := W.ice fun j => prices (some j)
    obtain ⟨iso⟩ := (ELine.cls_eq_iff ..).mp ((prices none).unique sees.plate)
    erw [(L.cloak.S.view_strict h c.i k Unit).pull_eq, EO.Profile.act_pull,
      W.legend, W.P.enamel_fringe p e d ice (c1_iso ((EQC.forget _).mapIso iso)),
      Op.scale_mul (locus.proper (u.closed (L.Snode h k).closed)).rep]
    exact congrArg (Op.scale _) (W.P.read_strict p z (fun w => Postmark.zero_eq w z)
      F.P square df _ (sees.cut.mono u B.sunny_subset))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Radiant
