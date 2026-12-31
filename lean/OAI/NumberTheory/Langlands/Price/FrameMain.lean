module

public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
public import OAI.NumberTheory.Langlands.Price.RelationAPI
public import OAI.NumberTheory.Langlands.Price.FrameAPI
import OAI.NumberTheory.Langlands.Price.Lift.Radial
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Convex

/-!
# Complement via relation and disk filling

P4 phase-measures, complement.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Lift

open DG CategoryTheory Metric

variable {C D : TriCat.{0}}

section Fill

variable [Deformation] [LinearDisk] [RelationAPI]

lemma respects_radial {E F : DGCat.{0}} [Stable E] [Stable F]
    {T : Lift C E.triCat} {U : Lift D F.triCat} {f : C ⥤ D}
    (g : Enh E F) (h : T.Respects U f g.h) {c : ℂ} (hc : ‖c‖ < 1) :
    (T.radial c).Respects (U.radial c) f g.h := by
  apply respects_of_zero h.source h.target
  · intro W a
    rw [T.radial_lin hc, U.radial_lin hc,
      LinearMap.add_apply, LinearMap.smul_apply, h.lin a, h.barLin a,
      LinearMap.add_apply, LinearMap.smul_apply]
    rfl
  intro P Q m
  obtain ⟨r,r0,r1⟩ := exists_between hc
  rw [← T.canvas_zero _ r0 r1, ← U.canvas_zero _ r0 r1]
  let A w := (T.canvas P c r w).1
  let B w := (U.canvas Q c r w).1
  have edge (w : ℂ) (hw : ‖w‖ = 1) :
      (A w).MapBounded (B w) g.h ∧
      (P.1.SendsHigh Q.1 f 0 → (A w).SendsHigh (B w) g.h 0) ∧
      (P.1.SendsLow Q.1 f 0 → (A w).SendsLow (B w) g.h 0) := by
    obtain ⟨i,j⟩ := edge_bounds r0 r1 hw
    have b := P.shear_mapBounded Q i m
    unfold A B
    rw [T.canvas_edge P r0 r1 hw, U.canvas_edge Q r0 r1 hw]
    exact ⟨Com.shear_mapBounded _ _ j (h.mapBounded _ _ b),
      fun a => Com.shear_sendsHigh _ _ j (h.high _ _ b (P.shear_sendsHigh Q i a)),
      fun a => Com.shear_sendsLow _ _ j (h.low _ _ b (P.shear_sendsLow Q i a))⟩
  have x := T.canvas_holo P r0 r1
  have y := U.canvas_holo Q r0 r1
  have n : ∃ w ∈ closedBall (0:ℂ) 1,
      (A w).Complete ∧ (B w).Complete ∧ (A w).MapBounded (B w) g.h :=
    ⟨1,by simp [mem_closedBall], (T.canvas ..).2, (U.canvas ..).2,
      (edge _ (by simp)).1⟩
  have z : (0:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  refine ⟨?_,
    fun a => (RelationAPI.high A B g).disk one_pos x y n
      (fun w hw => (edge w (by simpa [mem_sphere] using hw)).2.1 a) 0 z,
    fun a => (RelationAPI.low A B g).disk one_pos x y n
      (fun w hw => (edge w (by simpa [mem_sphere] using hw)).2.2 a) 0 z⟩
  obtain ⟨_,hw,-,-,b⟩ := n
  exact MapBounded.propagate (convex_closedBall _ _).isPreconnected
    x.continuousOn y.continuousOn hw b z

end Fill

/-! ### Frame on the half-plane -/

private def a (z : ℂ) := (1 - Complex.I * z)/2
private def b (z : ℂ) := (1 + Complex.I * z)/2
private def arg (z : ℂ) := (a z).arg / Real.pi

variable {z : ℂ}

private lemma re_pos (h : z ∈ uhp) : 0 < (a z).re := by
  simp [a]
  linarith [show 0 < z.im from h]

private lemma pos (h : z ∈ uhp) : 0 < ‖a z‖ :=
  (re_pos h).trans_le (Complex.re_le_norm _)

private lemma ray_eq (z) : (‖a z‖ : ℂ) * ray (arg z) = a z := by
  unfold ray arg
  rw [mul_div_cancel₀ _ Real.pi_pos.ne',Complex.norm_mul_exp_arg_mul_I]

private lemma lt (h : z ∈ uhp) : ‖b z / a z‖ < 1 := by
  rw [norm_div,div_lt_one (pos h)]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [a,b]
  nlinarith [show 0 < z.im from h]

variable [Deformation] [LinearDisk]

private def dress (T : Lift C D) (z : ℂ) :=
  (scaling D ‖a z‖ (arg z)).comp (T.radial (b z / a z))

private lemma dress_varies {X : Type} [TopologicalSpace X] {s : Set X}
    {T : X → Lift C D} (v : VariesOn T s)
    {z : X → ℂ} (c : ContinuousOn z s) (h : Set.MapsTo z s uhp) :
    VariesOn (fun x => dress (T x) (z x)) s := by
  have ca : ContinuousOn (fun x => a (z x)) s := by unfold a; fun_prop
  have cb : ContinuousOn (fun x => b (z x)) s := by unfold b; fun_prop
  have cr : ContinuousOn (fun x => arg (z x)) s :=
    (Complex.continuousOn_arg.comp ca (fun _ k => Or.inl (re_pos (h k)))).div_const _
  exact (scaling_varies ca.norm cr (fun _ k => pos (h k))).comp (radial_varies v
    (cb.div ca (fun _ k => norm_pos_iff.mp (pos (h k)))) (fun _ k => lt (h k)))

private lemma dress_frame (T : Lift C D) : T.IsFrame (dress T) where
  variesOn := dress_varies (variesOn_const T _) continuousOn_id (Set.mapsTo_id _)
  lin := by
    intro z h
    change ((scaling D _ _).lin.comp (T.radial (b z / a z)).lin) =
      a z • T.lin + b z • T.barLin
    rw [scaling_lin (pos h), ray_eq, radial_lin _ (lt h)]
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.add_apply, smul_add, smul_smul]
    rw [mul_div_cancel₀ _ (norm_pos_iff.mp (pos h))]
  at_I := by
    have x : a Complex.I = 1 := by norm_num [a]
    have y : b Complex.I = 0 := by norm_num [b]
    rw [dress,arg,x,y,norm_one,Complex.arg_one,zero_div,div_one,scaling_one,radial_zero]
    rfl

private lemma exists_frame (T : Lift C D) : T.IsFrame T.frame :=
  T.isFrame_frame_of_exists ⟨_,dress_frame T⟩

private lemma frame_eq (T : Lift C D) (h : z ∈ uhp) :
    T.frame z = dress T z := by
  have f := exists_frame T
  have g := dress_frame T
  have e w (hw : w ∈ uhp) : (T.frame w).lin = (dress T w).lin := by
    rw [f.lin hw,g.lin hw]
  refine Lift.ext (e z h) ?_
  funext P
  apply Subtype.ext
  refine eq_of_preconnected (p := fun w => ((T.frame w).run P).1)
    (q := fun w => ((dress T w).run P).1)
    (show IsPreconnected uhp from (convex_halfSpace_im_gt 0).isPreconnected)
    (continuous_subtype_val.comp_continuousOn (f.variesOn.run continuousOn_const))
    (continuous_subtype_val.comp_continuousOn (g.variesOn.run continuousOn_const)) ?_
    (show Complex.I ∈ uhp by simp [uhp]) ?_ h
  · intro w hw
    rw [(T.frame w).charge,(dress T w).charge,e _ hw]
  · rw [f.at_I,g.at_I]

end OAI.NumberTheory.Langlands.Price.Lift

namespace OAI.NumberTheory.Langlands.Price

public theorem proveFrame [Deformation] [LinearDisk] [RelationAPI] : FrameAPI where
  isFrame := Lift.exists_frame
  varies := by
    intro C D S _ s p z v c h
    refine ContinuousOn.congr (Lift.dress_varies v c h) ?_
    intro x hx
    dsimp
    rw [Lift.frame_eq _ (h hx)]
  respects := by
    intro C D E F _ _ T U f g z r h
    rw [Lift.frame_eq T h,Lift.frame_eq U h]
    exact (Lift.scaling_respects (Lift.pos h) _ r.target).comp
      (Lift.respects_radial g r (Lift.lt h))

end OAI.NumberTheory.Langlands.Price
