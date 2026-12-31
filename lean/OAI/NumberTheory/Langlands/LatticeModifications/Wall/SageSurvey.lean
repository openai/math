module

public import OAI.NumberTheory.Langlands.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.FullRational
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dispatch

/-! ## Surveying the slot projection via a lift to infinite level -/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Profile _root_.OAI.NumberTheory.Langlands.Witt

namespace Roster
variable (R : Roster) {A : R.Alg} [PerfectRing A R.p]

def station (g : R.RatGauge A) :=
  (latSpace.ghostAc ..).act (ghostGauge.rat g) (latSpace.std R.p R.n R.E A)

lemma station_mul (g h : R.RatGauge A) :
    R.station (g * h) = (latSpace.ghostAc ..).act (ghostGauge.rat g) (R.station h) := by
  rw [station,map_mul,Gr.Ac.mul_act]; rfl

lemma station_one :
    R.station (1 : R.RatGauge A) = latSpace.std R.p R.n R.E A := by rw [station,map_one,Gr.Ac.one_act]

lemma station_pt (g : R.RatGauge A) :
    R.station g = (Lats.ofFrame (Gauge.ghost g)).pt := by
  rw [Lats.ofFrame_eq,←latSpace.ghost_pt,Lats.pt_std]; rfl

lemma station_int (g : Gauge R.n R.E (R.Jet ⊤ A)) :
    R.station (Gauge.map (R.jetRat A) g) = latSpace.std R.p R.n R.E A := by
  rw [station_pt,←Lats.pt_std,←Lats.ofFrame_one]
  apply congrArg
  symm
  rw [Lats.ofFrame_eq_iff]
  refine ⟨Gauge.map (R.unjet A) g, ?_⟩
  rw [one_mul,IsScalarTower.algebraMap_eq _ (Laurent R.p A) _]
  rfl

lemma rat_shift (g : R.RatGauge A) :
    (ghostGauge.F R.p R.k R.n 1 R.σ).app (ghostGauge.rat g) =
      ghostGauge.rat (R.ratF A g) := (ghostGauge.rat_F _ _).symm

lemma station_F (g : R.RatGauge A) :
    (latSpace.F R.p R.k R.n 1 R.σ).app (R.station g) = R.station (R.ratF A g) := by
  rw [station,latSpace.F_gauge,latSpace.F_std,rat_shift]; rfl
end Roster

namespace Shape
open AG.Space

variable {R : Roster} (S : Shape R) {A : R.Alg} {l m s : ℕ∞}
    {w : List (Step R.n R.E)}

def columns (x : S.atlas ⊤ A) (i : R.I) :=
  (VertexData.map (R.jetRat A) (x i)).travel (fun _ => Laurent.pu ..)

variable [PerfectRing A R.p]

/-- Formulas for the projection to a relabeled slot. -/
structure Survey (x : S.atlas ⊤ A) (i : R.I) (z : uAtlas R.p R.k R.σ w m A) : Prop where
  base : z.base = latSpace.std R.p R.n R.E A
  vertex (j) : z.path.v j.val = R.station (S.columns x i j)
  clutch : z.clutch = isoJet.ofGauge m z.base (ghostGauge.rat (S.trip x i))

variable (h : S.Fits m l) (i : R.I) (hw : (S.profile i).word = w)

private lemma survey_top (x : S.atlas ⊤ A) :
    S.Survey x i (S.fileSlot x i) where
  base := S.fileSlot_base ..
  vertex j := by
    change ((S.run S.fits_max ≫ S.locate ⊤ i).app x).v _ = _
    rw [locate_top,Chain.pt_v,VertexData.steps_v,R.station_pt]
    congr 2
    rw [columns,Gauge.ghost,VertexData.map_travel,VertexData.walker,
      IsScalarTower.algebraMap_eq (WittVector R.p A) (Laurent R.p A) (Ghost R.p A)]
    congr 1
    exact funext fun _ => Units.ext (Lat.power_one.trans
      (map_natCast (algebraMap (Laurent R.p A) _) _).symm)
  clutch := by
    have e := (S.fileSlot x i).start
    rw [id_app] at e
    rw [←fileSlot_clutch,←e]
    exact (isoJet.ofGauge_fullGauge _).symm

lemma survey (x : S.atlas ⊤ A) :
    S.Survey x i ((S.voyage h i hw).app ((S.forget le_top).app x)) := by
  subst w
  rw [voyage_id,comp_app,←comp_app (f:=S.forget _), ← S.cross_run h S.fits_max le_top le_top]
  have hx := S.survey_top i x
  refine ⟨hx.base,hx.vertex,?_⟩
  change (isoJet.lower _).app (S.fileSlot x i).clutch = _
  rw [hx.clutch,isoJet.lower_ofGauge]
  rfl

lemma voyage_arrow (hs : S.throttle m = s) (z : (S.gd l).arr A) (b : S.Actor ⊤ A)
    (hb : b.Fits 0) (e : Actor.lower le_top b = z.actor) :
    ((S.voyageMap h i hw hs).arr.app z).val.1 =
      isoJet.ofGauge s (latSpace.std R.p R.n R.E A)
        (ghostGauge.rat (Actor.close i b)) := by
  subst w s; exact bell_of_actor h z b hb e i

lemma trim_lamp (x : S.atlas ⊤ A) (j : S.Aux) :
    (S.trimmings h).app ((S.forget le_top).app x) j =
      S.lamp j (Matrices.map (R.unjet A) x) := by
  rw [trimmings,comp_app,←comp_app (f:=S.forget _),
    ← S.cross_run h S.fits_max le_top le_top,run,
    Category.assoc,comp_app (f:=S.bridge _),bridge_top]
  rfl

omit [PerfectRing A R.p]

lemma up_slot (hl : 0 < l) (z : S.atlas l A) :
    ∃ x, (S.forget le_top).app x = z := by
  obtain ⟨x,rfl⟩ := jet_surj hl z
  exact ⟨_,forgetJet ..⟩

lemma up_arrow (hl : 0 < l) (z : (S.gd l).arr A) :
    ∃ x, (S.forgetMap le_top).arr.app x = z := by
  obtain ⟨r,x,rfl⟩ := Race.arrow_surj hl z
  exact ⟨Race.arrow _ r x, Reframe.Arrow.ext (forgetJet ..) (Race.lower_token ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
