module

public import OAI.NumberTheory.Langlands.LocalRecipe.Cat
public import OAI.CategoryTheory.Langlands.FBWin

import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Zooming formal bundles

If evaluated ranks stay bounded uniformly (a.e.), pass the tower to
the ultralimit, simultaneously rescaling depth units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable (R : LocalRecipe U C)

/-- Uniform bound on the evaluated ranks. -/
def ZoomOK (B : ∀ i, FB (C i)) : Prop :=
  ∃ b, ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, evlen e (win 1 (B i)) ≤ b

variable {X Y Z : ∀ i, FB (C i)}

namespace ZoomOK

variable {R}

theorem budget (hx : R.ZoomOK X) (d : I → ℝ) :
    R.Budget (fun i => win (d i) (X i)) := by
  obtain ⟨b,hx⟩ := hx
  refine ⟨b, hx.mono fun i hi => hi.mono fun e he => ?_⟩
  rw [Length.profile_win]
  split
  · exact he
  · exact ((evlen e).nonneg _).trans he

theorem moderate (hx : R.ZoomOK X) (d : ℝ) :
    R.Moderate (fun i => win (R.depth i d) (X i)) :=
  ⟨⟨d,Eventually.of_forall fun _ => killed_win _ _⟩, hx.budget _⟩

end ZoomOK

variable [Serre.Available.{max u v}]

section

variable (X) (hx : R.ZoomOK X)

@[instance_reducible]
def zoomWin (d : ℝ) : R.cat :=
  R.plan.obj _ (hx.moderate d)

theorem zoom_prefix {a b} (h : a ≤ b) :
    R.plan.map (R.zoomWin X hx b) (R.zoomWin X hx a) (fun i => down (X i) (R.depth_mono i h))
      ≫ₐ R.plan.map _ _ (fun i => up (X i) (R.depth_mono i h)) = tau (b-a) _ := by
  rw [← ULPlan.map_seq, ← R.map_tau]
  apply congrArg
  funext i
  rw [down_up, R.depth_sub]
  rfl

/-- Integral limiting tower. -/
@[instance_reducible]
def zoom : FB R.cat :=
  FB.Tower.toFB {
    obj := R.zoomWin X hx
    down h := R.plan.map _ _ (fun i => down (X i) (R.depth_mono i h))
    trans h k := by
      rw [← ULPlan.map_seq]
      apply congrArg
      funext i
      exact down_trans _ _ _
    epic _ := by
      apply ULPlan.map_epic
      exact Eventually.of_forall fun _ => epic_down _ _
    exact _ := by
      rw [← R.map_tau]
      apply ULPlan.map_exact
      exact Eventually.of_forall fun _ => exact_tau_down _ _
    prefix_exists h := ⟨_, R.zoom_prefix X hx h, by
      apply ULPlan.map_monic
      exact Eventually.of_forall fun _ => monic_up _ _⟩
  }

@[simp] theorem rep_win_zoom (d : ℝ) (i : I) :
    (win d (R.zoom X hx)).rep i = win (R.depth i d) (X i) := rfl

theorem down_zoom {a b} (h : a ≤ b) :
    down (R.zoom X hx) h = R.plan.map _ _ (fun i => down (X i) (R.depth_mono i h)) := rfl

theorem up_zoom {a b} (h : a ≤ b) :
    up (R.zoom X hx) h = R.plan.map _ _ (fun i => up (X i) (R.depth_mono i h)) := by
  apply (epic_down (R.zoom X hx) h).cancel.mp
  rw [down_up]
  exact (R.zoom_prefix X hx h).symm

end

section

variable (hx : R.ZoomOK X) (hy : R.ZoomOK Y)

/-- Zooming an integral arrow, defined window-by-window. -/
def zoomMap (f : ∀ i, Mor (X i) (Y i)) : Mor (R.zoom X hx) (R.zoom Y hy) :=
  FB.mkMor (fun d => R.plan.map _ _ (fun i => (win (R.depth i d)).map (f i))) (by
    intro a b h
    rw [down_zoom,down_zoom, ← ULPlan.map_seq, ← ULPlan.map_seq]
    apply congrArg
    funext i
    exact down_nat (f i) (R.depth_mono i h))

variable (hz : R.ZoomOK Z)
variable (f : ∀ i, Mor (X i) (Y i))

theorem win_zoomMap (d : ℝ) :
    (win d).map (R.zoomMap hx hy f) = R.plan.map _ _ (fun i => (win (R.depth i d)).map (f i)) :=
  rfl

theorem zoomMap_aid :
    R.zoomMap hx hx (fun i => aid (X i)) = aid _ := by
  refine FB.ext fun d => ?_
  simp only [win_zoomMap, AF.map_aid]
  exact R.plan.map_aid _

theorem zoomMap_add (f' : ∀ i, Mor (X i) (Y i)) :
    R.zoomMap hx hy (fun i => f i + f' i) = R.zoomMap hx hy f + R.zoomMap hx hy f' :=
  FB.ext fun d => R.plan.map_add (win d (R.zoom X hx)) (win d (R.zoom Y hy))
    (fun i => (win _).map (f i)) (fun i => (win _).map (f' i))

variable (g : ∀ i, Mor (Y i) (Z i))

theorem zoomMap_seq :
    R.zoomMap hx hz (fun i => f i ≫ₐ g i) = R.zoomMap hx hy f ≫ₐ R.zoomMap hy hz g := by
  refine FB.ext fun d => ?_
  simp only [win_zoomMap, AF.map_seq]
  rw [← ULPlan.map_seq]

theorem zoomMap_congr_ae (f' : ∀ i, Mor (X i) (Y i)) (h : ∀ᶠ i in U.f, f i = f' i) :
    R.zoomMap hx hy f = R.zoomMap hx hy f' := by
  refine FB.ext fun d => ?_
  rw [win_zoomMap,win_zoomMap]
  apply ULPlan.map_congr_ae
  exact h.mono fun i hi => congrArg (win (R.depth i d)).map hi

theorem zoomMap_mono (h : ∀ᶠ i in U.f, (f i).StrictMono) :
    (R.zoomMap hx hy f).StrictMono := by
  intro d
  rw [win_zoomMap]
  apply ULPlan.map_monic
  exact h.mono fun i hi => hi (R.depth i d)

theorem zoomMap_epi (h : ∀ᶠ i in U.f, (f i).StrictEpi) :
    (R.zoomMap hx hy f).StrictEpi := by
  intro d
  rw [win_zoomMap]
  apply ULPlan.map_epic
  exact h.mono fun i hi => hi (R.depth i d)

theorem zoomMap_short (h : ∀ᶠ i in U.f, StrictShort (f i) (g i)) :
    StrictShort (R.zoomMap hx hy f) (R.zoomMap hy hz g) := by
  intro d
  rw [win_zoomMap,win_zoomMap]
  apply ULPlan.map_short
  exact h.mono fun i hi => hi (R.depth i d)

end

variable {B : Ac} (F : ∀ i, AF B (FB (C i))) (ok : ∀ A, R.ZoomOK (fun i => F i A))

/-- Zooming an additive functor. -/
@[instance_reducible]
def zoomFrom : AF B (FB R.cat) where
  obj A := R.zoom _ (ok A)
  map f := R.zoomMap (ok _) (ok _) (fun i => (F i).map f)
  map_aid A := by simp only [AF.map_aid, zoomMap_aid]
  map_seq {A B D} f g := by
    simp only [AF.map_seq]
    exact R.zoomMap_seq (ok A) (ok B) (ok D) _ _
  map_add f g := by simp only [AF.map_add, zoomMap_add]

theorem zoomFrom_map {A D} (f : Mor A D) :
    (R.zoomFrom F ok).map f = R.zoomMap (ok A) (ok D) (fun i => (F i).map f) := rfl

omit [Serre.Available] in
theorem zoomOK_zero : R.ZoomOK (fun _ => 0) := by
  refine ⟨0,Eventually.of_forall fun _ => Eventually.of_forall fun e => ?_⟩
  exact (evlen e).zero.le

omit [Serre.Available] in
theorem ZoomOK.bip {R : LocalRecipe U C} (hx : R.ZoomOK X) (hy : R.ZoomOK Y) :
    R.ZoomOK (fun i => bip (X i) (Y i)) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hy⟩ := hy
  refine ⟨a+b, ?_⟩
  filter_upwards [hx,hy] with i hx hy
  filter_upwards [hx,hy] with e hx hy
  exact ((evlen e).bip (win 1 (X i)) (win 1 (Y i))).trans_le (add_le_add hx hy)

omit [Serre.Available] in
theorem scale_win_one (i : I) (e : Eval (C i)) (X : FB (C i)) :
    R.scale i e (win (R.depth i 1) X) = evlen e (win 1 X) := by
  rw [R.scale_apply, (evlen e).win_eq X (R.depth i 1),
    max_eq_left (R.positive i).le, mul_div_cancel_left₀ _ (R.positive i).ne']

theorem tendsto_zoom_rank (X : ∀ i, FB (C i)) (hx : R.ZoomOK X) :
    Tendsto (fun i => ∫ e, evlen e (win 1 (X i)) ∂R.law i) U.f
      (𝓝 (len R.cat (win 1 (R.zoom X hx)))) := by
  simpa only [R.mean_apply, rep_win_zoom,R.scale_win_one] using
    R.transfers (win 1 (R.zoom X hx))

end OAI.NumberTheory.Langlands.LocalRecipe
