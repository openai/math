module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Coupons

/-!
# Two-sided slit profiles

Along the connector merge both layers. We preheat the inputs as
far as both the enhancement and the ordinary polynomial coupon bounds
allow; this leaves the pad slitted over a wedge.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)

/-- Merged profile. -/
def joint (f : ℂ → ℝ) (z : Space) := (g.h z)⁺ + f z.snd

lemma joint_eq (f : ℂ → ℝ) (z : Space) :
    g.joint f z = max (f z.snd) (g.h z + f z.snd) := by
  rw [joint, max_comm, posPart_def, ← max_add_add_right, zero_add]

lemma pl_joint {f} (hf : IsPL f) : IsPL (g.joint f) :=
  g.convex_hp.isPL.add (hf.comp_linear plane)

def roof := g.joint g.sky
def shelf (z) := min (g.roof z) (g.reserve z)
def load (s u) := g.joint (g.sea s u)
def hot (s z) := min (g.load s J.T z) (g.poly s z)

lemma pl_roof : IsPL g.roof := g.pl_joint g.sky_in.pl
lemma pl_shelf : IsPL g.shelf := g.pl_roof.min (g.convex_shield _).isPL
lemma pl_common : IsPL g.common :=
  g.convex_hp.isPL.add (((convexD.comp_linear plane).const_mul g.tpos.le).isPL)

variable {s : Spot}

lemma pl_load (hs : J.Fit s) {u} (hu : u ≤ J.H) : IsPL (g.load s u) :=
  g.pl_joint (g.sea_in hs hu).pl
lemma pl_hot (hs : J.Fit s) : IsPL (g.hot s) :=
  (g.pl_load hs (J.T_le.trans J.b_le)).min (g.convex_poly hs).isPL

lemma common_le : g.common ≤ g.shelf :=
  fun _ => le_min (add_le_add le_rfl (g.sky_ge _)) (le_add_of_nonneg_right
    (mul_nonneg g.apos.le (P.env_nn _)))

lemma load_le (s) : g.load s 0 ≤ g.hot s := fun _ =>
  le_min (add_le_add le_rfl (g.sea_enhance ..)) (le_max_of_le_right
    (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (P.crest_le ..) g.apos.le))))

lemma hot_le (s) : g.hot s ≤ g.load s J.T := fun _ => min_le_left ..

lemma supply_roof (l) (z : J.Factor → Space) :
    g.roof (∑ k, z k) ≤ ∑ k, g.load (J.factor k) (J.extra l k) (z k) := by
  unfold roof load joint
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · apply max_le _ (Finset.sum_nonneg (fun _ _ => posPart_nonneg _))
    change g.hMap (∑ k, z k) ≤ _
    rw [map_sum]
    exact Finset.sum_le_sum (fun _ _ => le_max_left ..)
  · change g.sky (plane (∑ k, z k)) ≤ _
    rw [map_sum]
    exact g.supply_sky l (plane ∘ z)

lemma supply_shelf (z : J.Factor → Space) :
    g.shelf (∑ k, z k) ≤ ∑ k, g.hot (J.factor k) (z k) := by
  by_cases h : ∀ k, g.poly (J.factor k) (z k) ≤ g.hot (J.factor k) (z k)
  · exact min_le_of_right_le ((g.supply_reserve z).trans (Finset.sum_le_sum (fun k _ => h k)))
  obtain ⟨l, hl⟩ := not_forall.mp h
  apply min_le_of_left_le
  apply (g.supply_roof l z).trans
  apply Finset.sum_le_sum
  intro i _
  unfold Job.extra
  split
  · subst i
    exact le_min le_rfl (le_of_not_ge (fun e => hl (le_min e le_rfl)))
  · exact g.load_le _ _

/-- The two pad profiles to interpolate. -/
def untilted (z) := max (g.sky z.snd) (g.shelf z)
def tilted (z) := max (g.h z + g.sky z.snd) (g.shelf z)

def slit (z) := (1/2) * g.untilted z + (1/2) * g.tilted z

lemma pl_untilted : IsPL g.untilted :=
  (g.sky_in.pl.comp_linear plane).max g.pl_shelf

lemma pl_tilted : IsPL g.tilted :=
  (g.convex_h.isPL.add (g.sky_in.pl.comp_linear plane)).max g.pl_shelf

lemma common_untilted (z) : g.common z ≤ g.untilted z := le_max_of_le_right (g.common_le _)
lemma common_tilted (z) : g.common z ≤ g.tilted z := le_max_of_le_right (g.common_le _)

lemma roof_eq (z) : g.roof z = max (g.sky z.snd) (g.h z + g.sky z.snd) :=
  g.joint_eq _ _

lemma shelf_le (z) : g.shelf z ≤ g.roof z := min_le_left ..

lemma untilted_le (z) : g.untilted z ≤ g.roof z :=
  max_le (by rw [g.roof_eq]; exact le_max_left ..) (g.shelf_le _)
lemma tilted_le (z) : g.tilted z ≤ g.roof z :=
  max_le (by rw [g.roof_eq]; exact le_max_right ..) (g.shelf_le _)

lemma common_slit : g.common ≤ g.slit := by
  intro z
  rw [slit]
  linarith only [g.common_untilted z, g.common_tilted z]

lemma slit_le : g.slit ≤ g.roof := by
  intro z
  rw [slit]
  linarith only [g.untilted_le z, g.tilted_le z]

lemma roof_stage (z) : g.roof z = g.common z + g.a * P.stagePad z.snd := by
  rw [roof,joint,Stage.sky,g.base_apply,← add_assoc]
  rfl

private lemma small_guard (i z) (h :
    g.guards J.last z < P.line J.last i (J.x z.snd) + J.T*i.val) :
    P.guard J.γ J.last i (J.x z.snd) (J.w z.snd) (g.u z) ≤ J.last.q * P.d / 2 := by
  apply le_of_not_ge
  intro far
  exact h.not_ge (((add_le_add le_rfl (P.charge i J.bonus_le)).trans
    (P.bar_high J.fit_last _ far)).trans (g.le_guards ..))

lemma bonus_cov (l z) : aff (g.bonus l) z ≤ max (g.reserve z) (g.roof z) := by
  apply (g.bonus_le ..).trans
  rw [g.roof_stage]
  rcases le_or_gt (P.line J.last l.1 (J.x z.snd) + J.T*l.1.val) (g.guards J.last z) with h|h
  · exact le_max_of_le_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h g.apos.le))
  exact le_max_of_le_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (P.guard_pad J.bonus_le (g.small_guard _ _ h)) g.apos.le))

lemma wedge_of_gap (z) (h : g.reserve z < g.roof z) : (g.u z, z.snd) ∈ wedge J := by
  rw [g.roof_stage, reserve,shield,add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ g.apos] at h
  have a := (P.env_nn _).trans_lt h
  obtain ⟨e,lo,hi,b⟩ := P.pad_radius a
  obtain ⟨i,m⟩ := P.pad_line a
  rw [e] at m
  have t := g.small_guard i z (h.trans_le m)
  refine ⟨e,b,lo,hi,?_⟩
  change |g.u z| ≤ _ * D z.snd
  rw [e]
  exact guard_normal J.fit_last (t.trans (half_le_self (mul_nonneg J.fit_last.pos.le P.dpos.le)))

lemma deficit_half (z) : g.roof z - g.slit z ≤ g.deficit z / 2 := by
  unfold slit
  rcases le_or_gt (g.roof z) (g.reserve z) with h|h
  · have a : g.roof z ≤ g.shelf z := le_min le_rfl h
    have b : g.shelf z ≤ g.untilted z := le_max_right ..
    have c : g.shelf z ≤ g.tilted z := le_max_right ..
    linarith only [a,b,c,g.deficit_nonneg z]
  rw [deficit,flag,indicator_of_mem (g.wedge_of_gap z h)]
  simp only [u,abs_div,abs_of_pos g.scale_pos,mul_div_cancel₀ _ g.scale_pos.ne']
  rw [g.roof_eq]
  have a : g.sky z.snd ≤ g.untilted z := le_max_left ..
  have b : g.h z + g.sky z.snd ≤ g.tilted z := le_max_left ..
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [a,b,neg_le_abs (g.h z)])
    (by linarith only [a,b,le_abs_self (g.h z)])

lemma joint_base : g.joint g.base = g.common := by
  funext z
  rw [joint,g.base_apply]
  rfl

lemma joint_near {B : Body} {f a c} (h : InBand a c B f) :
    g.joint B =ᶠ[𝓝 0] g.joint f := by
  filter_upwards [(show Continuous (fun z : Space => D z.snd) by fun_prop).continuousAt.eventually
    (gt_mem_nhds (by simpa using h.pos : D (0 : Space).snd < a))] with z hz
  exact congrArg (_ + ·) ((h.le _).eq_of_not_lt (fun t => hz.not_gt (h.mem _ t).1))

lemma joint_le {B : Body} {f a c} (h : InBand a c B f) : g.joint B ≤ g.joint f :=
  fun _ => add_le_add le_rfl (h.le _)

lemma roof_near : g.common =ᶠ[𝓝 0] g.roof :=
  g.joint_base ▸ g.joint_near g.sky_in

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
