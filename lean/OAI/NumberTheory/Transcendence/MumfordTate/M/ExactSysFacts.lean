module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBasic
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysSums
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Semipure
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure

/-! # Splitting and weights in the realization category -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry Cell Deep Groups

local notation "s" => algebraMap ℚ ℂ

variable (pp : PP) {n m : Type}
  [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Sys ⊥ n} {Y : Sys ⊥ m} {w : ℤ}

lemma closed : (GeometricAt pp ⊥).TensorClosed :=
  (sysRule pp ⊥).closed

lemma geo_frame {A : Cell (SchFT ℚ)} {i : ℤ} (r : A.Frames s i n) :
    GeometricAt pp ⊥ (r.sys pp ⊥) :=
  (sysRule pp ⊥).geometric_rat _

variable [RealizationKit]

variable {pp} in
lemma isPure (hx : GeometricAt pp ⊥ X) (hw : X.PureWeight RI.hod w) :
    PurePart pp X :=
  ⟨hx,hx.isMHS.exhausts.semipure_iff.mpr hw.isHom_diagTwo⟩

lemma pure_closed : (PurePart pp).TensorClosed :=
  (closed pp).purePart (fun {_} _ _ {_} hx => hx.isMHS.exhausts)

lemma pure_tate [SysFacts pp] : PurePart pp tateSys :=
  isPure (geometric_tateSys pp) tateSys_tateAction.pureWeight

variable {pp} in
lemma geo_twist [SysFacts pp] (hx : GeometricAt pp ⊥ X) (t : ℤ) :
    GeometricAt pp ⊥ (X.tateTwist tateSys t) :=
  (closed pp).tateTwist hx (pure_tate pp).1 t

variable [Geo.Mixed]

section
variable {A : SchFT ℚ} [Smooth A.π] [IsProjective A.π] {i : ℤ}
  (r : (single A).Frames s i n)

lemma smooth_projective : (r.sys pp ⊥).PureWeight RI.hod i :=
  r.arch_pureWeight ⊥

lemma smooth_proj_twist (t : ℤ) :
    ((r.sys pp ⊥).tateTwist tateSys t).PureWeight RI.hod (i - 2 * t) :=
  (smooth_projective pp r).tateTwist tateSys_tateAction t

lemma pure_smooth_projective : PurePart pp (r.sys pp ⊥) :=
  isPure (geo_frame pp r) (smooth_projective pp r)

end

variable {pp} [SysFacts pp] [FrameRule.Reduction] [HodgePolar]

lemma split (hy : GeometricAt pp ⊥ Y) (hw : Y.PureWeight RI.hod w)
    (hs : X.Subquotient Y) : SplitsOff X Y := by
  have p := hy.polarizable bot_le hw
  obtain ⟨j,hj,hi⟩ := p.subquotient_iff_mono.mp hs
  obtain ⟨q,hq,e⟩ := p.split_mono hj hi
  exact ⟨_,_,hq,hj,e⟩

/-- A pure geometric system presented as a subquotient of a
geometric measured target is itself a measured target if it's on
the lowest weight of the target. -/
lemma low_target (hy : GeometricAt pp ⊥ Y) (ht : MeasurementTarget pp Y)
    (hw : X.PureWeight RI.hod w) (hl : Y.W RI.hod (w-1) = ⊥)
    (hs : X.Subquotient Y) : MeasurementTarget pp X := by
  have hgood := hy.goodWeights bot_le
  have he := hy.isMHS.exhausts
  have weights : Y.Weights RI.hod := ⟨he,hgood.isSub_W⟩
  obtain ⟨_,Z,f,hf,hi,hr,-,htop⟩ := weights.exists_sub w
  have sub := RSys.Subquotient.of_mono hf hi
  obtain ⟨q,j,_,hj,e⟩ := split ((closed pp).subquotient hy sub)
    (RSys.pureWeight_of_W (sub.W_bot he hl) htop)
    (hs.of_W_le_range he hf hr.ge (hw.W_top (he.subquotient hs)))
  exact target_mono (target_mono ht hf hi) hj (minj_of_leftInverse e)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
