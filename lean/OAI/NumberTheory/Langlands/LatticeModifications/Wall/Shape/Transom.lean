module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Crosswind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Window.Pane

import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.GD

/-!
Window identification
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

open Ground _root_.OAI.NumberTheory.Langlands.Witt Profile

def tab (m : ℕ) (i : R.I) : S.balcony m ⟶ R.meadow (S.PaneIdx i) ×ₛ R.tt m :=
  prod.lift (prod.fst ≫ meadow.reindex (S.paneInk i)) (prod.snd ≫ R.feed m ≫ pi.π _ i)

namespace Window
variable {S} (x : S.FullMat (baseAlg R.k)) (i : R.I) {m : ℕ}

lemma emit_feed (d : R.knob m A) :
    teich.emitGauge ((R.feed m).app d i) =
    Gauge.map (WittVector.map (core.proj _ _).hom.toRingHom) (tune d i) := by
  unfold tune teich.emitGauge
  rw [← Teich.gauge_map]
  congr 1
  exact R.feed_proj d i

abbrev cut (z : S.balcony m A) := (spread i S).app ((S.tab m i).app z).1
abbrev wood (z : S.balcony m A) := paint (total x (cut i z)) i

lemma wood_walker (z : S.balcony m A) (j) :
    (paint (foyer x z) i).walker j = (wood x i z).walker j := by
  refine Eq.trans ?_ (walker x i z.1 (cut i z) j ?_)
  · induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [VertexData.walker_succ, VertexData.walker_succ, ih]
      rfl
  · intro k _ b
    exact (spread_pane i ((S.tab m i).app z).1 ⟨k,b⟩).symm

lemma wood_finisher (z : S.balcony m A) :
    (paint (foyer x z) i).finisher =
      (wood x i z).finisher * Gauge.map (algebraMap _ _)
        (teich.emitGauge ((R.feed _).app z.2 i)) := by
  rw [VertexData.finisher_eq,VertexData.finisher_eq,wood_walker,
    mul_assoc,← map_mul,emit_feed]
  congr 2
  unfold wood paint
  rw [VertexData.last_map, VertexData.last_map, ← map_mul]
  rfl

lemma post_tab [PerfectRing A R.p] (z : S.balcony m A) :
    (pane x i m ≫ post S i m).app ((S.tab m i).app z) =
      isoJet.pt m (Lats.std _ _ _ _) (paint (foyer x z) i).finisher := by
  rw [pane_post,wood_finisher]
  unfold isoBundle.Pen.chart
  simp only [isoBundle.lift_jet, isoJet.comp_app, tool,
    ornament, comp_app]
  simp only [isoJet.refl_follow, teich.bead_app, pb.fst_app, city_app]
  exact isoJet.follow_pt_eq ..

lemma wood_steps [PerfectRing A R.p] (z : S.balcony m A) :
    (paint (foyer x z) i).steps = (wood x i z).steps := by
  refine Path.ext_of_le fun n hn => ?_
  let j : (S.profile i).Vertex := ⟨n,Nat.lt_succ_of_le hn⟩
  change (paint (foyer x z) i).steps.v j = (wood x i z).steps.v j
  rw [VertexData.steps_v,VertexData.steps_v,wood_walker]

lemma pane_tab :
    S.tab m i ≫ pane x i m = overlook x m ≫ S.city m ≫ pi.π _ i := by
  apply PerfectLocal.hom_ext R.p
  intro A _ z
  refine Subtype.ext (Prod.ext ?_ rfl)
  change _ = (uAtlas ..).map _ (VertexData.reach ..)
  rw [VertexData.map_reach]
  refine returnLeg.ext ?_ ?_ (post_tab x i z)
  · exact ((pane x i m).app _).property
  · have e := congrArg (fun f => (f.app ((S.tab m i).app z)).1.1.1.1) (pane_leave x i m)
    change _ = ((city x i m).app (cut i z)).1.1.path at e
    rw [city_app] at e
    exact e.trans (congrArg Chain.pt (wood_steps x i z).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Window
