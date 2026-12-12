module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtCartan
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDolbeault
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-! # The ∂̄ equation on products

Existence on any relatively compact sub-product with no
cohomological assumptions on factors. The proof takes
Cauchy–Green primitives in successive directions.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open Module Wirtinger OAI.NumberTheory.Transcendence.Analytic
open scoped QuickTower

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E] {u v : Set E} {x : E} {f g : E → Ext E}
  {p q : ℤ}

lemma dbar_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dbar (f + g) x = dbar f x + dbar g x := by
  simp [dbar_symbol, fderiv_add hf hg]

lemma dbar_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dbar (f - g) x = dbar f x - dbar g x := by
  simp [dbar_symbol, fderiv_sub hf hg]

/-- Smooth form of the given type on a domain in coordinates. -/
structure SmoothTypeOn (u : Set E) (p q : ℤ) (f : E → Ext E) : Prop where
  smooth ⦃x : E⦄ : x ∈ u → ContDiffAt ℝ ∞ f x
  type ⦃x : E⦄ : x ∈ u → (f x).HasType p q

namespace SmoothTypeOn

lemma zero : SmoothTypeOn u p q 0 :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => hasType_zero ..⟩

variable (h : SmoothTypeOn u p q f)
include h

lemma mono (he : v ⊆ u) : SmoothTypeOn v p q f :=
  ⟨fun _ hx => h.smooth (he hx), fun _ hx => h.type (he hx)⟩

lemma diff (hx : x ∈ u) : DifferentiableAt ℝ f x :=
  (h.smooth hx).differentiableAt (by simp)

lemma add (hg : SmoothTypeOn u p q g) : SmoothTypeOn u p q (f + g) :=
  ⟨fun _ hx => (h.smooth hx).add (hg.smooth hx),
    fun _ hx => (h.type hx).add (hg.type hx)⟩

lemma sub (hg : SmoothTypeOn u p q g) : SmoothTypeOn u p q (f - g) :=
  ⟨fun _ hx => (h.smooth hx).sub (hg.smooth hx),
    fun _ hx => (h.type hx).sub (hg.type hx)⟩

lemma congr (hu : IsOpen u) (he : EqOn f g u) : SmoothTypeOn u p q g :=
  ⟨fun _ hx => (h.smooth hx).congr_of_eventuallyEq
      ((hu.eventually_mem hx).mono fun _ hy => (he hy).symm),
    fun _ hx => he hx ▸ h.type hx⟩

lemma insMinus (v : E) : SmoothTypeOn u p (q-1) (fun y => Ext.insMinus v (f y)) :=
  ⟨fun _ hx => (h.smooth hx).post_linear _, fun _ hx => (h.type hx).insMinus v⟩

variable [Plots E] [IsHolModel E]

lemma smoothOn (hu : IsOpen u) : SmoothOn f u :=
  (smoothOn_iff hu).mpr (fun _ hx => (h.smooth hx).contDiffWithinAt)

variable [CManifold E]

lemma hasType_ofModel (hu : IsOpen u) :
    (Form.ofModel (D:=⟨u, hu⟩) f (h.smoothOn hu)).HasType p q :=
  Form.hasType_of_model (fun _ hx => by rw [Form.eval_id_ofModel hx]; exact h.type hx)


omit h in
lemma of_form {U : Opens E} {α : Form E U} (ha : α.HasType p q) :
    SmoothTypeOn U p q (α.eval id) :=
  ⟨fun _ hx => (α.smoothOn_eval_id hx).contDiffAt, fun _ _ => ha.eval Form.holAt_id⟩

lemma dbar_sq (hu : IsOpen u) (hx : x ∈ u) : dbar (dbar f) x = 0 := by
  let U : Opens E := ⟨u, hu⟩
  let a := Form.ofModel (D:=U) f (h.smoothOn hu)
  have he : (Form.dbar a).eval id =ᶠ[𝓝 x] dbar f :=
    (hu.eventually_mem hx).mono fun _ hy => Form.eval_dbar_ofModel (D:=U) _ hy
  rw [← dbar_congr he, ← Form.eval_dbar _ Form.holAt_id (Tests.id (U:=U) hx), Form.dbar_dbar,
    Form.eval_zero]

lemma dbar (hu : IsOpen u) : SmoothTypeOn u p (q+1) (Ext.dbar f) :=
  (of_form (h.hasType_ofModel hu).dbar).congr hu fun _ hx =>
    Form.eval_dbar_ofModel _ hx

end SmoothTypeOn

/-- Extension by zero after multiplication with a cutoff.
Only the relative support condition inside the target region matters. -/
lemma SmoothTypeOn.cutoff (h : SmoothTypeOn u p q f) {c : E → ℂ}
    (hc : ContDiff ℝ ∞ c)
    (hs : ∀ x ∈ v, x ∉ u → ∀ᶠ y in 𝓝 x, c y = 0) :
    SmoothTypeOn v p q (fun y => c y • f y) := by
  constructor
  · intro x hx
    by_cases he : x ∈ u
    · exact hc.contDiffAt.smul (h.smooth he)
    refine (contDiffAt_const (c:=0)).congr_of_eventuallyEq ?_
    filter_upwards [hs x hx he] with y hy
    simp [hy]
  · intro x hx
    by_cases he : x ∈ u
    · exact (h.type he).smul _
    rw [(hs x hx he).self_of_nhds, zero_smul]
    exact hasType_zero ..

lemma exists_axis_cutoff [Plots E] [IsHolModel E]
    (hu : IsOpen u) (hc : IsCompact (closure v)) (he : closure v ⊆ u) :
    ∃ c : E → ℂ, ∃ R > 0, ContDiff ℝ ∞ c ∧
      (∀ x ∈ v, c x = 1) ∧
      (∀ x, x ∉ u → ∀ᶠ y in 𝓝 x, c y = 0) ∧
      (∀ x ∈ v, ∀ z, ‖z‖ = R → c (x + z) = 0) := by
  obtain ⟨b,hb,hs,hc,-,eq⟩ := exists_bump_compact hc (hu.mem_nhdsSet.mpr he)
  have one (x : E) (hx : x ∈ v) : b x = 1 :=
    (eq.filter_mono (nhds_le_nhdsSet (subset_closure hx))).self_of_nhds
  obtain ⟨r,hr,bd⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  refine ⟨fun x => b x, r+r+1, by positivity,
    Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.mpr fun x => (hb x).contDiffAt),
    fun x hx => by simp [one x hx], fun x hx => ?_, fun x hx z hz => ?_⟩
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
    simp [hy]
  · rw [Complex.ofReal_eq_zero]
    by_contra hn
    have hx' := bd x (subset_tsupport _ (show b x ≠ 0 from by rw [one x hx]; simp))
    have hy := bd _ (subset_tsupport _ hn)
    have := norm_sub_le (x+z) x
    rw [add_sub_cancel_left, hz] at this
    linarith

lemma SmoothTypeOn.extend [Plots E] [IsHolModel E] (h : SmoothTypeOn u p q f)
    (hu : IsOpen u) (hc : IsCompact (closure v)) (he : closure v ⊆ u) :
    ∃ g, SmoothTypeOn univ p q g ∧ EqOn g f v := by
  obtain ⟨c,_,-,hc,ho,hz,-⟩ := exists_axis_cutoff hu hc he
  exact ⟨_, h.cutoff hc (fun x _ => hz x), fun x hx => by simp [ho x hx]⟩

end Ext

namespace Ext

section Solve

variable {J : Type*} [Fintype J] {p q : ℤ}
  {f : (J → ℂ) → Ext (J → ℂ)}

private abbrev axis (i : J) := Pi.basisFun ℂ J i

private lemma dm_off_axis {i j : J} (hne : i ≠ j) {b : ℂ → ℂ}
    (hb : ContDiff ℝ ∞ b) (x : J → ℂ) :
    dm (axis j) (fun y => b (y i)) x = 0 := by
  classical
  let L := ContinuousLinearMap.proj (φ:=fun _ => ℂ) (R:=ℂ) i
  change minus (fderiv ℝ (b ∘ (L.restrictScalars ℝ)) x) _ = _
  rw [fderiv_comp x (hb.differentiable (by simp) _) (L.restrictScalars ℝ).differentiableAt,
    (L.restrictScalars ℝ).fderiv, (isPlus_restrictScalars L).minus_pre]
  simp [axis, L, hne]


private def Killed (u : Set (J → ℂ)) (f : (J → ℂ) → Ext (J → ℂ)) (j : J) :=
  ∀ x ∈ u, insMinus (axis j) (f x) = 0

/-- If a candidate primitive is annihilated by the j-th contraction,
subtracting its differential kills direction j iff the corresponding
one-variable equation holds. -/
private lemma killed_after {v : Set (J → ℂ)} (hv : IsOpen v)
    {g : (J → ℂ) → Ext (J → ℂ)} (hg : SmoothTypeOn v p q g) {j : J}
    (hk : Killed v g j) (hd : ∀ x ∈ v, dm (axis j) g x = insMinus (axis j) (f x)) :
    Killed v (f - dbar g) j := by
  intro x hx
  rw [Pi.sub_apply, map_sub, insMinus_dbar_eq (hg.diff hx) ((hv.eventually_mem hx).mono hk),
    hd x hx, sub_self]

/-- Multiplication by a cutoff in a different direction, with extension,
preserves killed directions *and* holomorphy in those directions. -/
private lemma cutoff_killed {u w : Set (J → ℂ)} (hu : IsOpen u)
    (h : SmoothTypeOn u p q f) (hd : ∀ x ∈ u, dbar f x = 0)
    {j : J} (hj : Killed u f j)
    {c : (J → ℂ) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hz : ∀ x ∈ w, x ∉ u → ∀ᶠ y in 𝓝 x, c y = 0)
    (hm : ∀ x, dm (axis j) c x = 0) (x) (hx : x ∈ w) :
    insMinus (axis j) (c x • f x) = 0 ∧
    dm (axis j) (fun y => c y • f y) x = 0 := by
  by_cases he : x ∈ u
  · have hmf := insMinus_dbar_eq (h.diff he) ((hu.eventually_mem he).mono hj)
    rw [map_smul, hj x he, dm_smul (hc.differentiable (by simp) _) (h.diff he),
      hm, ← hmf, hd x he]
    simp
  · have hz' : (fun y => c y • f y) =ᶠ[𝓝 x] (fun _ => 0) :=
      (hz x hx he).mono fun y hy => by simp [hy]
    rw [hz'.eq_of_nhds, dm_of_eq hz', dm_const]
    simp

/-- The induction step: only the i-th coordinate needs shrinking.
Use a cutoff in that direction for taking the Cauchy primitive.
Then contract to get g. -/
private lemma step {u : J → Set ℂ} {v : Set (J → ℂ)} (i : J)
    (hu : ∀ j, IsOpen (u j)) (hv : IsOpen v) (sub : v ⊆ univ.pi u)
    {s : Set ℂ} (hs : IsCompact (closure s)) (he : closure s ⊆ u i)
    (hv' : ∀ x ∈ v, x i ∈ s)
    (h : SmoothTypeOn (univ.pi u) p q f)
    (hd : ∀ x ∈ univ.pi u, dbar f x = 0) :
    ∃ g, SmoothTypeOn v p (q-1) g ∧ Killed v (f - dbar g) i ∧
      ∀ j, i ≠ j → Killed (univ.pi u) f j → Killed v (f - dbar g) j := by
  classical
  have ou := isOpen_set_pi (finite_univ (α:=J)) (fun j _ => hu j)
  let w := {x : J → ℂ | ∀ j, j ≠ i → x j ∈ u j}
  have mem {x} (hx : x ∈ v) (z : ℂ) : x + z • axis i ∈ w := by
    intro j hj
    simpa [axis, hj] using sub hx j trivial
  obtain ⟨b,R,hR,hb,ho,hz,hbR⟩ := exists_axis_cutoff (hu i) hs he
  let c (x : J → ℂ) := b (x i)
  have hc : ContDiff ℝ ∞ c := hb.comp (contDiff_apply ℝ ℂ i)
  have hz' (x) (hx : x ∈ w) (hne : x ∉ univ.pi u) : ∀ᶠ y in 𝓝 x, c y = 0 := by
    have hn : x i ∉ u i := by
      intro hii; apply hne
      intro j _
      by_cases hj : j = i
      · rwa [hj]
      · exact hx j hj
    exact (continuous_apply i).continuousAt.eventually (hz _ hn)

  let F := fun x => c x • f x
  have hF : SmoothTypeOn w p q F := h.cutoff hc hz'
  have hFs {x} (hx : x ∈ v) := fun z => hF.smooth (mem hx z)
  let H := primitive (axis i) R F
  have hH : SmoothTypeOn v p q H :=
    ⟨fun _ hx => contDiffAt_primitive (hFs hx) R,
      fun _ hx => hasType_primitive R (hFs hx) (fun z => hF.type (mem hx z))⟩
  have hg := hH.insMinus (axis i)


  refine ⟨_, hg, killed_after hv hg (fun x _ => insMinus_insMinus ..) (fun x hx => ?_), ?_⟩
  · have hFR (z : ℂ) (hz : ‖z‖ = R) : F (x + z • axis i) = 0 := by
      simp [F, c, axis, hbR _ (hv' x hx) z hz]
    have hdm : dm (axis i) H x = f x :=
      (dm_primitive (hFs hx) hR.le hFR).trans (by simp [F, c, ho _ (hv' x hx)])
    rw [dm_insMinus (hH.diff hx), hdm]
  · intro j hne hj
    have hk := cutoff_killed ou h hd hj hc hz' (dm_off_axis hne hb)
    refine killed_after hv hg (fun x hx => ?_) (fun x hx => ?_)
    · have hz : insMinus (axis j) (H x) = 0 :=
        insMinus_primitive_eq_zero R (hFs hx) fun z => (hk _ (mem hx z)).1
      dsimp only
      rw [insMinus_comm, hz, map_zero, neg_zero]
    · have hz : dm (axis j) H x = 0 :=
        (dm_primitive_comm (hFs hx) (axis j) R).trans <|
          primitive_eq_zero (fun z => (hk _ (mem hx z)).2) R
      rw [dm_insMinus (hH.diff hx), hz, map_zero, hj x (sub hx)]


private lemma solve_aux [LinearOrder J] (hq : 0 < q)
    {u v : J → Set ℂ} (hv : ∀ i, IsOpen (v i)) (hc : ∀ i, IsCompact (closure (v i)))
    (t : Finset J) (hu : ∀ i, IsOpen (u i)) (sub : ∀ i, v i ⊆ u i)
    (hsub : ∀ i ∈ t, closure (v i) ⊆ u i)
    (h : SmoothTypeOn (univ.pi u) p q f)
    (hd : ∀ x ∈ univ.pi u, dbar f x = 0)
    (hk : ∀ j ∉ t, Killed (univ.pi u) f j) :
    ∃ g, SmoothTypeOn (univ.pi v) p (q-1) g ∧ EqOn (dbar g) f (univ.pi v) := by
  induction t using Finset.induction_on generalizing u f with
  | empty =>
    refine ⟨0, .zero, fun x hx => ?_⟩
    have hx' := pi_mono (fun i _ => sub i) hx
    have hz := (h.type hx').eq_zero_of_insMinus (Pi.basisFun ℂ J) hq
      (fun j => hk j (by simp) x hx')
    rw [hz]
    exact dbar_const ..
  | @insert i t hi ih =>
    let w := Function.update u i (v i)
    have wi : w i = v i := Function.update_self ..
    have wj (j) (hne : j ≠ i) : w j = u j := Function.update_of_ne hne ..
    have wr (j) : IsOpen (w j) ∧ v j ⊆ w j ∧ w j ⊆ u j := by
      by_cases hj : j = i
      · rw [hj, wi]; exact ⟨hv i, Subset.rfl, sub i⟩
      · rw [wj j hj]; exact ⟨hu j, sub j, Subset.rfl⟩
    have wsub (j) (hj : j ∈ t) : closure (v j) ⊆ w j := by
      rw [wj j (ne_of_mem_of_not_mem hj hi)]
      exact hsub j (Finset.mem_insert_of_mem hj)
    have ow : IsOpen (univ.pi w) := isOpen_set_pi (finite_univ) fun j _ => (wr j).1
    have vu : univ.pi v ⊆ univ.pi w := pi_mono fun j _ => (wr j).2.1
    have wu : univ.pi w ⊆ univ.pi u := pi_mono fun j _ => (wr j).2.2

    obtain ⟨g,hg,hki,hkj⟩ := step i hu ow wu (hc i) (hsub i (Finset.mem_insert_self ..))
      (fun _ hx => wi ▸ hx i trivial) h hd
    have hgd := hg.dbar ow
    rw [sub_add_cancel] at hgd
    have hd' (x) (hx : x ∈ univ.pi w) : dbar (f - dbar g) x = 0 := by
      rw [dbar_sub (h.diff (wu hx)) (hgd.diff hx), hg.dbar_sq ow hx, hd x (wu hx), sub_self]
    have hk' (j) (hj : j ∉ t) : Killed (univ.pi w) (f - dbar g) j := by
      by_cases he : j = i
      · rwa [he]
      exact hkj j (Ne.symm he) (hk j (by simp [he,hj]))
    obtain ⟨g',hg',he⟩ := ih (fun j => (wr j).1) (fun j => (wr j).2.1) wsub
      ((h.mono wu).sub hgd) hd' hk'
    refine ⟨_, hg'.add (hg.mono vu), fun x hx => ?_⟩
    rw [dbar_add (hg'.diff hx) (hg.diff (vu hx)), he hx, Pi.sub_apply, sub_add_cancel]

/-- Solve ∂̄ after restricting to a smaller product. -/
theorem SmoothTypeOn.solve_pi {u v : J → Set ℂ} (h : SmoothTypeOn (univ.pi u) p q f)
    (hd : ∀ x ∈ univ.pi u, Ext.dbar f x = 0) (hq : 0 < q)
    (hu : ∀ i, IsOpen (u i)) (hv : ∀ i, IsOpen (v i))
    (hc : ∀ i, IsCompact (closure (v i))) (hs : ∀ i, closure (v i) ⊆ u i) :
    ∃ g, SmoothTypeOn (univ.pi v) p (q-1) g ∧ EqOn (Ext.dbar g) f (univ.pi v) := by
  let := LinearOrder.lift' _ (Fintype.equivFin J).injective
  exact solve_aux hq hv hc Finset.univ hu
    (fun i => subset_closure.trans (hs i)) (fun i _ => hs i) h hd (by simp)

open Metric in
theorem SmoothTypeOn.solve_local {u : Set (J → ℂ)} (h : SmoothTypeOn u p q f)
    (hd : ∀ x ∈ u, Ext.dbar f x = 0) (hq : 0 < q) {x} (hx : u ∈ 𝓝 x) :
    ∃ v, IsOpen v ∧ x ∈ v ∧ v ⊆ u ∧
      ∃ g, SmoothTypeOn v p (q-1) g ∧ EqOn (Ext.dbar g) f v := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  refine ⟨ball x t, isOpen_ball, mem_ball_self ht,
    (ball_subset_ball ht'.le).trans hs, ?_⟩
  rw [ball_pi x hr] at hs
  rw [ball_pi x ht]
  exact (h.mono hs).solve_pi (fun y hy => hd y (hs hy)) hq
    (fun _ => isOpen_ball) (fun _ => isOpen_ball)
    (fun i => by rw [closure_ball (x i) ht.ne']; exact isCompact_closedBall ..)
    (fun i => by rw [closure_ball (x i) ht.ne']; exact closedBall_subset_ball ht')

end Solve

end Ext
end OAI.NumberTheory.Transcendence.Analytic
