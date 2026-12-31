module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageTurn
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Catch
import OAI.NumberTheory.Langlands.AG.GD.PerfectTest
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair

/-! ## Descent of rotation to finite precision -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space uAtlas isoJet

namespace Shape.Rotor

variable {R : Roster} {S : Shape R} {r : S.Rotor} {l l' : ℕ∞}

/-- Second arm of the span over `S.gd l`. -/
abbrev second (r : S.Rotor) (w : l' ≤ l) :=
  (S.forgetMap w).trans (r.matrixMap l')

section

variable {i : R.I} {u v : List (Step R.n R.E)}
    (d : (r.wheel i).Ahead u v)
    {m m' : ℕ∞} (k : S.Fits m l) (k' : r.dst.Fits m' l')
    (e : Room v m' m)
    (ee : Room v (r.dst.throttle m') (S.throttle m))
    (w : l' ≤ l)

abbrev gd (d : (r.wheel i).Ahead u v) (m' : ℕ∞) :=
  (action R.p R.k R.σ (r.dst.voyageRoom (m:=m') i d.dst rfl)).gd

abbrev old := S.voyage k i d.src ≫ rotate R.p R.k R.σ u v e

abbrev left : (S.gd l).Map (gd d m') (old d k e) :=
  (S.voyageMap k i d.src rfl).trans (rotateMap R.p R.k R.σ e
    (S.voyageRoom i d.src rfl) (r.dst.voyageRoom i d.dst rfl) ee)

abbrev right := (r.second w).trans (r.dst.voyageMap k' i d.dst rfl)

abbrev first := S.forget le_top ≫ old d k e

variable {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]

def link (x : S.atlas ⊤ A) : (gd d m').arr A :=
  let z := (first d k e).app x
  ⟨(ofGauge _ z.base (ghostGauge.rat (S.kick x i u.length)), z), src_ofGauge ..⟩

lemma link_map (f : A ⟶ B) (x : S.atlas ⊤ A) :
    link d k e ((S.atlas ⊤).map f x) =
      (gd d m').arr.map f (link d k e x) := by
  refine Subtype.ext (Prod.ext ?_ ((first d k e).naturality ..))
  change ofGauge .. = (isoJet ..).map _ (ofGauge ..)
  rw [map_ofGauge,←ghostGauge.rat_map,← map_kick,Hom.naturality]
  rfl

include ee in
lemma link_congr {x y : S.atlas ⊤ A}
    (h : (S.forget (le_top : l ≤ ⊤)).app x = (S.forget le_top).app y) :
    link d k e x = link d k e y := by
  have hz : (first d k e).app x = (first d k e).app y :=
    congrArg (old d k e).app h
  refine Subtype.ext (Prod.ext ?_ hz)
  have hb : (latSpace.ghostAc ..).act ((ghostGauge.rat (S.kick x i u.length))⁻¹)
      (latSpace.std R.p R.n R.E A) = ((first d k e).app x).base := by
    rw [←kick_base d e (S.survey k i d.src x),←Gr.Ac.mul_act,
      inv_mul_cancel,Gr.Ac.one_act]; rfl
  have hx := kick_congr i h (src_len d).symm (ee.trans k.spare)
  rw [Roster.Rings,map_inv,map_inv] at hx
  have hy := hx.inv
  rw [hb,inv_inv,inv_inv] at hy
  change ofGauge .. = ofGauge ..
  rw [←hz]; exact hy

omit [PerfectRing A R.p] in
lemma second_at (x : S.atlas ⊤ A) :
    (r.matrix l').app ((S.forget w).app ((S.forget le_top).app x)) =
      (r.dst.forget le_top).app ((r.matrix ⊤).app x) := by
  rw [forget_forget,matrix_forget]

lemma link_tgt (x : S.atlas ⊤ A) :
    (gd d m').tgt.app (link d k e x) =
      (r.dst.voyage k' i d.dst).app
        ((r.matrix l').app ((S.forget w).app ((S.forget le_top).app x))) := by
  rw [second_at]
  exact kick_rotate d e (S.survey k i d.src x)
    (r.dst.survey k' i d.dst ((r.matrix ⊤).app x)) _
    (link d k e x).property

open Actor (close)
variable (b : (S.gd ⊤).arr A)

abbrev lowArrow (l : ℕ∞) (b : (S.gd ⊤).arr A) : (S.gd l).arr A :=
  (S.forgetMap le_top).arr.app b

lemma right_jet :
    ((right d k' w).arr.app (lowArrow l b)).val.1 =
      ofGauge _ (latSpace.std R.p R.n R.E A)
        (ghostGauge.rat (close i (r.actor b.src b.actor))) :=
  r.dst.voyage_arrow k' i d.dst _ ((r.second w).arr.app (lowArrow l b)) _
    (r.zero_fits b.fits _) (by
      change _ = r.actor ((S.forget w).app ((S.forget le_top).app b.src))
        (Actor.lower w (Actor.lower le_top b.actor))
      rw [Actor.lower_lower,forget_forget,r.actor_lower])

lemma left_jet :
    ((left d k e ee).arr.app (lowArrow l b)).val.1 =
      ofGauge _ ((first d k e).app b.src).base (ghostGauge.rat (close i b.actor)) := by
  let h := S.voyage_arrow k i d.src rfl (lowArrow l b) _ b.fits rfl
  have s := (left d k e ee).src (lowArrow l b)
  change _ = (first d k e).app b.src at s
  rw [←s]
  suffices ∀ {N} {j : isoJet R.p R.k R.n R.E (S.throttle m) A}
      (hj : j = ofGauge _ N (ghostGauge.rat (close i b.actor))) {M} (t),
      shift (r.dst.throttle m') j M t = ofGauge _ M (ghostGauge.rat (close i b.actor)) by
    exact this h _
  rintro _ _ rfl _ _
  rw [shift_ofGauge]

lemma follow_val {s} {j j' : isoJet R.p R.k R.n R.E s A} {L L'} {g g'}
    (h : j = ofGauge _ L (ghostGauge.rat g)) (h' : j' = ofGauge _ L' (ghostGauge.rat g'))
    {t} :
    follow j j' t = ofGauge _ L (ghostGauge.rat (g' * g)) := by
  subst j j'; rw [follow_ofGauge,map_mul]

lemma link_val (x : S.atlas ⊤ A) :
    (link d k e x).val.1 = ofGauge _ ((first d k e).app x).base
      (ghostGauge.rat (S.kick x i u.length)) := rfl

lemma link_nat {s t} :
    (gd d m').comp (link d k e b.src) ((right d k' w).arr.app (lowArrow l b)) s =
    (gd d m').comp ((left d k e ee).arr.app (lowArrow l b))
      (link d k e ((S.gd ⊤).tgt.app b)) t := by
  refine Subtype.ext (Prod.ext ?_ ((left d k e ee).src (lowArrow l b)).symm)
  refine (follow_val (link_val ..) (right_jet ..)).trans ?_
  refine Eq.trans ?_ (follow_val (left_jet ..) (link_val ..)).symm
  rw [← kick_act d b.fits]
  rfl

local instance : Zariski (gd d m').arr := by
  change Zariski (pb (isoJet.src ..) (uAtlas.foot R.p R.k R.σ _ _))
  infer_instance

lemma solution :
    ∃ D : GD.Transform (left d k e ee) (right d k' w),
      ∀ {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ⊤ A),
        D.obj.app ((S.forget le_top).app x) = link d k e x :=
  GD.transform_of_test R.p (S.forgetMap le_top)
    (fun x => S.up_slot k.right_pos x)
    (fun a => S.up_arrow k.right_pos a) _ _ (link d k e)
    (link_map d k e) (link_congr d k e ee)
    (fun x => ⟨rfl,link_tgt d k k' e w x⟩)
    (fun b => link_nat d k k' e ee w b)

end

private lemma via_core {Y : Space R.k} {f g : S.atlas l ⟶ Y}
    (h : ∀ {A : R.Alg} [PerfectRing A R.p] (x : S.atlas l A), f.app x = g.app x) :
    f = g := by
  have := (S.atlas_affine l).isIso_coreProj R.p
  rw [← cancel_epi ((S.atlas l).coreProj R.p)]
  exact Space.hom_ext fun A x =>
    (f.naturality (core.proj R.p A) x).trans
      ((congrArg _ (h x)).trans (g.naturality _ _).symm)

/-- Auxiliary lamps do not change. -/
lemma unchanged (r : S.Rotor) (w : l' ≤ l)
    {m m' : ℕ∞} (k : S.Fits m l) (k' : r.dst.Fits m' l') :
    S.trimmings k = (S.forget w ≫ r.matrix l') ≫ r.dst.trimmings k' := by
  apply via_core
  intro A _ z
  obtain ⟨x,rfl⟩ := S.up_slot k.right_pos z
  rw [Space.comp_app,Space.comp_app,second_at]
  funext j
  rw [trim_lamp,trim_lamp]
  apply (perfection.proj_bijective R.p).1
  rw [proj_lamp]
  exact (r.dst.proj_lamp j
    (Matrices.map (R.unjet A) ((r.matrix ⊤).app x))).symm

lemma composed (r : S.Rotor) (w : l' ≤ l)
    {X : Space R.k} {G : GD X} {f : X ⟶ S.atlas l} (F : G.Map (S.gd l) f) :
    r.Nimble F (F.trans (r.second w)) where
  aux k k' := congrArg (f ≫ ·) (r.unchanged w k k')
  turn {i u v} d {m m' s s'} k k' hs hs' e ee := by
    subst s s'
    obtain ⟨D,hD⟩ := solution d k k' e ee w
    refine ⟨D.pre F, ?_⟩
    intro A _ z b c hz hc
    change ∃ L, (D.obj.app (f.app z)).val.1 = _
    rw [←hz,Badge.low,hD]
    rw [link_val,hc.kick d]
    exact ⟨_,rfl⟩

end Shape.Rotor

private lemma map_ext {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f : X ⟶ Y} {F F' : G.Map H f} (e : F.arr = F'.arr) : F = F' := by
  cases F; cases F'; cases e; rfl

public theorem sageRotor (R : Roster) : SageRotor R where
  nimble := by
    intro S r X G l l' f f' F F' h
    obtain ⟨w,e⟩ := h
    change F'.arr = (F.trans (r.second w)).arr at e
    obtain rfl := GD.sameObj e
    rw [map_ext e]
    exact r.composed w F

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
