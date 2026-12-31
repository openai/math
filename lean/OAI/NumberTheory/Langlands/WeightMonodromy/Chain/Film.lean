module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Metric
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.EN.CapBasic

/-!
# Film comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Thread Filter Topology EN

variable {p : ℕ} [Fact p.Prime] {J : Job}

def Job.smoke (J : Job) (R : ℝ) (s : Spot) : Profile := fun z => J.rear R s (dir z)

lemma Job.smoke_tap (J : Job) (R s) : IsTap (J.smoke R s) := by
  rw [show J.smoke R s = outline (J.rear R s) 0 by ext; simp [smoke,outline]]
  exact outline_isTap ..

lemma Job.smoke_nonneg (J : Job) (R s z) : 0 ≤ J.smoke R s z := Body.nonneg ..

namespace Stencil

variable (P : Stencil J)

def crestImage (s) := shadow (P.crest s 0)

def padImage := shadow P.stagePad

/-- Stage family with heater n (up to clamp below). -/
def setup (R a n : ℝ) (hR : 0 ≤ R) (ha : 0 < a) : Stage P :=
  ⟨R,hR,a,ha,max (a*P.top) n,le_max_left ..⟩

variable {P}

lemma Stage.shadow_desk (S : Stage P) (s) :
    shadow (S.seaEx s 0) = S.a • P.crestImage s := by
  ext
  simp [shadow,seaEx,crestImage,mul_div_assoc]

lemma Stage.shadow_pad (S : Stage P) :
    shadow S.skyEx = S.a • P.padImage := by
  ext
  simp [shadow,skyEx,padImage,mul_div_assoc]

end Stencil

namespace Cup

open Stencil

variable (c : Cup p J) (P : Stencil J)
  {T : Thermal (Cp p)} {G : Geo finiteKit} (C : Thread.Input T G)


def source (R a : ℝ) (s) :=
  C.ray c.single.lab (a • J.smoke R s) (a • P.crestImage s) (fun _ => c.v)

def wash (a : ℝ) :=
  C.ray c.single.lab (a • (0 : Profile)) (a • P.padImage) (fun _ => c.v)

def image (R a) :=
  ((c.source P C R a J.left) ⊗ₑ (c.source P C R a J.right)) ⊗ₑ (c.wash P C a)

variable [PictureAPI] [FreshAPI] (r : T.Rated) {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
include r

private lemma singleFilm {q g} (hq : IsTap q) {B : ℝ → Body}
    (hB : ∀ᶠ t in atTop, Realized q t (B t)) {f}
    (hf : Band J.bottom (4*J.Q) f) (e : shadow f = g) :
    C.Film (C.ray c.single.lab q g (fun _ => c.v))
      (fun t => T.sensorOne c.single.lab (B t) f (fun _ => c.v)) := by
  exact C.pictureLaw.film c.single.lab (q := c.q) (y := fun _ (_ : Unit) => c.v)
    (f := fun _ => f) (g := fun _ => g) (c.slot r) hq hB (fun _ => ⟨_,c.band hf⟩)
    (fun _ => EventuallyEq.of_eq e)

lemma source_film {s} (hs : J.Fit s) :
    C.Film (c.source P C R a s) (fun n => c.desk T (P.setup R a n hR ha) s) := by
  let S := P.setup R a 0 hR ha
  have shows : ∀ᶠ t in atTop, Realized (a • J.smoke R s) t ((P.setup R a t hR ha).body s) := by
    filter_upwards [eventually_ge_atTop (a*P.top)] with t ht
    intro z hz
    rw [Stage.body_apply,D_dir hz]
    simp [setup,Job.smoke,max_eq_right ht,add_comm]
  exact c.singleFilm C r ((J.smoke_tap R s).smul ha.le) shows (S.sea_band hs J.Hpos.le)
    (f := fun z => a * P.crest s 0 z) (g := a • P.crestImage s) (S.shadow_desk s)


lemma wash_film :
    C.Film (c.wash P C a) (fun n => c.screen T (P.setup R a n hR ha)) := by
  let S := P.setup R a 0 hR ha
  have shows : ∀ᶠ t in atTop, Realized (a • (0 : Profile)) t (P.setup R a t hR ha).base := by
    filter_upwards [eventually_ge_atTop (a*P.top)] with t ht
    intro z hz
    rw [Stage.base_apply,D_dir hz]
    simp [setup,max_eq_right ht]
  exact c.singleFilm C r (q := a • (0 : Profile)) ((IsTap.const 0).smul ha.le) shows S.sky_band
    (f := fun z => a * P.stagePad z) (g := a • P.padImage) S.shadow_pad

lemma film :
    C.Film (c.image P C R a) (fun n => c.still T (P.setup R a n hR ha)) :=
  C.pictureLaw.film_prod
    (C.pictureLaw.film_prod
      (c.source_film P C r hR ha J.leaf_left.toFit)
      (c.source_film P C r hR ha J.leaf_right.toFit))
    (c.wash_film P C r hR ha)


include hR ha

lemma kick_image [PanelKick] (hs : c.Small P a) :
    J.kick a / area ≤ EN.displacement c.shear (c.image P C R a) ^ 2 := by
  have f := c.film P C r hR ha
  have m := C.pictureLaw.film_metric f (C.pictureLaw.film_gate f c.shear.symm)
  rw [← displacement_symm, EN.displacement,dist_comm]
  refine ge_of_tendsto m (.of_forall fun t => ?_)
  exact div_le_div_of_nonneg_right
    (PanelKick.bound c r (P.setup R a t hR ha) hs C.M) area_pos.le

end Cup
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
