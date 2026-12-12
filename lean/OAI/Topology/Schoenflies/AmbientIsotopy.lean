import OAI.Analysis.PeriodicSmoothing
import OAI.Geometry.Manifold.IsotopyExtension
import OAI.Geometry.Manifold.SupportedIsotopy
import OAI.Topology.Schoenflies.EarRemoval
import OAI.Topology.Schoenflies.EarTheorem
import OAI.Topology.Schoenflies.TriangleIsotopy

/-!
Smoothing and extending the polygonal isotopy gives the planar smooth Schönflies theorem. An ambient
isotopy with compact support carries every regular smooth Jordan curve to a round circle.
-/

namespace OAI.Topology.Schoenflies

noncomputable section
open Function Filter _root_.Topology Set Metric
open scoped _root_.Topology ContDiff

open OAI.Analysis.PeriodicSmoothing

private abbrev ParameterPlane := ℝ × ℝ

private def timeCutoff (t : ℝ) : ℝ := Real.smoothTransition (4*t-2)

def IsRegularFamily (F : Schoenflies.ParameterPlane→ℂ) :=
  ∀ t : ℝ, IsJordanCurve (fun x => F (t, x)) ∧ ∀ x, deriv (fun s => F (t, s)) x ≠ 0

lemma exists_smooth_isotopy {f g : PlaneCurve} (w : RegularlyIsotopic f g) (a : ContDiff ℝ ∞ f)
    (b : ContDiff ℝ ∞ g) :
    ∃ F : Schoenflies.ParameterPlane→ℂ, ContDiff ℝ ∞ F ∧ IsRegularFamily F ∧
      (∀x t, t ≤ 0→F (t, x) = f x) ∧ (∀x t, 1 ≤ t→ F (t, x) = g x) := by
  obtain ⟨F, l, h, k⟩ := w
  have c (t : ℝ) : timeCutoff t ∈ unitIntervalSet :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have r {t : ℝ} (h : t ∈ Iio (1/3 : ℝ)) : timeCutoff t = 0 := Real.smoothTransition.zero_of_nonpos (by change t < 1/3 at h; linarith)
  have R {t : ℝ} (h : t ∈ Ioi (4/5 : ℝ)) : timeCutoff t = 1 := Real.smoothTransition.one_of_one_le (by change 4/5 < t at h; linarith)
  let φ := uncurry F ∘ (fun p : Schoenflies.ParameterPlane => (timeCutoff p.1, p.2))
  have E : Continuous timeCutoff:=by unfold timeCutoff; fun_prop
  have p : Continuous φ :=
    l.cont.comp_continuous ((E.comp continuous_fst).prodMk continuous_snd) fun p => ⟨c _, trivial⟩
  have S (x : Schoenflies.ParameterPlane) : PositiveSlopeAt φ x := by
    obtain ⟨M, N, m, n, B, ε, i, j⟩ := l.positive_secants _ (c x.1) x.2
    have e : ∀ᶠ y in 𝓝 x, timeCutoff y.1 ∈ M ∧ y.2 ∈ N :=
      (tendsto_nhdsWithin_iff.mpr ⟨(E.comp continuous_fst |>.continuousAt), Eventually.of_forall (fun y : Schoenflies.ParameterPlane => c y.1)⟩ |>.eventually m).and ((continuousAt_snd : ContinuousAt Prod.snd x).eventually n)
    obtain ⟨d, u, v⟩ := Metric.mem_nhds_iff.mp e
    refine ⟨d, u, ε⁻¹ • B, fun a k b r p t => ?_⟩; simp only [smul_apply, smul_eq_mul, φ, Function.comp_apply, Function.uncurry_apply_pair, p, ←mul_sub, le_inv_mul_iff₀ i, j _ (v r).1 _ (v k).2 _ (v r).2 t.le]
  let W := Iio (1/3 : ℝ) ∪ Ioi (4/5 : ℝ)
  let U := Iic (0 : ℝ) ∪ Ici (1 : ℝ)
  have A (x : Schoenflies.ParameterPlane) (s : x.1 ∈ W) : ContDiffAt ℝ ∞ φ x := by
    obtain s|s:= s
    · refine (a.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [ (isOpen_Iio.preimage continuous_fst).mem_nhds s] with y e
      change F (timeCutoff y.1) y.2 = f y.2; rw [r e, h]
    refine (b.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ (isOpen_Ioi.preimage continuous_fst).mem_nhds s] with y e
    change F (timeCutoff y.1) y.2 = g y.2; rw [R e, k]
  obtain ⟨d, i, j, m, u, v⟩ :=
    exists_smooth_approximation p (f := φ) (K := unitIntervalSet) (L := 1)
      (fun t => (l.curve _ (c t)).period) zero_lt_one isCompact_Icc
    (fun t _ => (l.curve _ (c t)).injective_mod_period) (fun x _ => S x) (show IsClosed U from isClosed_Iic.union isClosed_Ici) (show IsOpen W from isOpen_Iio.union isOpen_Ioi) (union_subset_union (Iic_subset_Iio.mpr (by norm_num)) (Ici_subset_Ioi.mpr (by norm_num))) A zero_lt_one
  have L {t : ℝ} (e : t ≤ 0) : (fun s : ℝ => d (t, s)) = f := funext fun s => by
    refine ((m (t, s) (Or.inl e)).self_of_nhds).symm.trans ?_
    change F (timeCutoff t) s = _; rw [r (show t < 1/3 by linarith), h]
  have H {t : ℝ} (e : 1 ≤ t) : (fun s : ℝ => d (t, s)) = g := funext fun s => by
    refine ((m (t, s) (Or.inr e)).self_of_nhds).symm.trans ?_
    change F (timeCutoff t) s = _; rw [R (show 4/5 < t by linarith), k]
  refine ⟨d, i, ?_ , fun x t v => congrFun (L v) x, fun x t v => congrFun (H v) x⟩
  have rb(t)(e : t ∈ unitIntervalSet) : IsJordanCurve (fun s => d (t, s)) ∧ ∀ x, deriv (fun s : ℝ => d (t, s)) x ≠ 0 := ⟨⟨j t, i.continuous.comp (continuous_const.prodMk continuous_id), v t e⟩, fun x => deriv_ne_zero ((u (t, x) e).1) (by apply Differentiable.differentiableAt; exact (i.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide))⟩
  intro t
  by_cases e : t ∈ unitIntervalSet; exact rb _ e
  simp only [unitIntervalSet, mem_Icc, not_and, not_le] at e
  rcases le_or_gt t 0 with h|h
  · rw [L h, ←L (t := 0) le_rfl]; exact rb _ (left_mem_Icc.mpr zero_le_one)
  rw [H (e h.le).le, ←H (t := 1) le_rfl]
  exact rb _ (right_mem_Icc.mpr zero_le_one)

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric OAI.Geometry.Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology Manifold Classical
noncomputable section

open OAI.Analysis.PeriodicSmoothing
variable {F : ℝ×ℝ→ℂ} (v : IsRegularFamily F) {d : ℝ}

abbrev curveAt (F : ℝ×ℝ→ℂ) (d : ℝ) : PlaneCurve := fun t => F (d, t)

private lemma exists_near_parameter {f : PlaneCurve} (x y : ℝ) (F : IsJordanCurve f) :
    ∃ z ∈ Ico (x-1/2) (x+1/2), ∃m : ℤ, z = y + m • (1 : ℝ) ∧ f z = f y := by
  obtain ⟨m, h, _⟩ := existsUnique_add_zsmul_mem_Ico (a := (1 : ℝ)) zero_lt_one y (x-1/2)
  exact ⟨_, by convert h using 1; ring_nf, m, rfl, F.period.zsmul m y⟩
include v
private lemma eq_of_eq_at_time {x y : ℝ} (h : F (d, x) = F (d, y)) t : F (t, x) = F (t, y) := by
  obtain ⟨z, ⟨l, r⟩, m, M, E⟩ := exists_near_parameter x y (v d).1
  have e : F (d, x) = F (d, z) := h.trans E.symm
  rcases lt_trichotomy z x with j|j|j
  · exact ((v d).1.injective_mod_period _ _ j (by linarith) e.symm).elim
  · rw [←j, M]; exact (v t).1.period.zsmul m y
  exact ((v d).1.injective_mod_period _ _ j (by linarith) e).elim

open OAI.Geometry.Skein OAI.Geometry.Manifold.IsotopyExtension
  OAI.Geometry.Manifold.IsotopyExtension.JetGluing

private def extensionData (F : ℝ×ℝ→ℂ) (d : ℝ) : JetCondition ℂ ℝ ℂ where
 K := range (curveAt F d)
 values x := if h : x.2 ∈ range (curveAt F d) then F (x.1, h.choose) else x.2
 allowedDerivative _ _ := True
 affine _ _ _ _ _ _ := trivial

private lemma extensionData_apply (t y : ℝ) :
    (extensionData F d).values (t, F (d, y)) = F (t, y) := by
 dsimp [extensionData]; split_ifs with h
 exact eq_of_eq_at_time v h.choose_spec t
 exfalso; apply h;exact ⟨_, rfl⟩

private lemma exists_local_left_inverse (i : ContDiff ℝ ∞ F) (x : ℝ) :
    ∃ G : ℂ→ℝ, G ∘ curveAt F d =ᶠ[𝓝 x] id ∧ ∀ᶠ y in 𝓝 (F (d, x)), ContDiffAt ℝ ∞ G y := by
  let z := deriv (curveAt F d) x
  let Λ := (1 : ℝ →ₗ[ℝ]ℝ).smulRight z
  obtain ⟨l, h⟩ :=
    LinearMap.exists_leftInverse_of_injective Λ (LinearMap.ker_eq_bot'.mpr fun _
        p => (smul_eq_zero.mp (show _ • z = 0 from p)).resolve_right ((v d).2 x))
  let L := l.toContinuousLinearMap
  have m:L z=1:=by rw[show z=Λ 1 by simp [Λ]]; change l (Λ _) = _; rw [← LinearMap.comp_apply,h]; rfl
  let f := L ∘ curveAt F d
  have K : ContDiff ℝ ∞ (curveAt F d) := i.comp (contDiff_const.prodMk contDiff_id)
  have o : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f x := by
    apply Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv
      ((Eventually.of_forall fun u => (L.contDiff.comp K).contDiffAt))
    have w :=
      (L.hasFDerivAt.comp_hasDerivAt x (K.differentiable
            (by simp)|>.differentiableAt.hasDerivAt)).hasFDerivAt
    refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
    apply ContinuousLinearMap.ext; intro t
    rw[w.fderiv]; change t = _; simp [show L (deriv (curveAt F d) x) = (1 : ℝ) from m]
  let y := o.localInverse
  exact ⟨(y : ℝ→ℝ) ∘ L, o.localInverse_eventuallyEq_left, (L.continuous.continuousAt.eventually
    (y.open_source.mem_nhds o.localInverse_mem_source)).mono fun _ h => (y.contMDiffAt h).contDiffAt.comp _ L.contDiff.contDiffAt⟩

private lemma local_parametrization (x : ℝ) {P : ℝ→Prop} (u : ∀ᶠ s in 𝓝 x, P s) :
    ∀ᶠ y in 𝓝 (F (d, x)), y ∈ range (curveAt F d) → ∃ s, P s ∧ F (d, s) = y := by
  let S := Icc (x-1/2) (x+1/2)
  let W := S ∩ (interior {s|P s})ᶜ
  have h : IsClosed (curveAt F d '' W) :=
    ((isCompact_Icc.inter_right isOpen_interior.isClosed_compl).image ((v d).1.cont)).isClosed
  have p : F (d, x) ∈ (curveAt F d '' W)ᶜ := by
    rintro ⟨s, ⟨w, k⟩, e⟩
    apply k; rcases lt_trichotomy s x with j|j|j
    · exact ((v d).1.injective_mod_period _ _ j (by linarith[w.1]) e).elim
    · exact j ▸ mem_interior_iff_mem_nhds.mpr u
    exact ((v d).1.injective_mod_period _ _ j (by linarith[w.2]) e.symm).elim
  filter_upwards [h.isOpen_compl.mem_nhds p] with y m f
  obtain ⟨t, rfl⟩ := f
  obtain ⟨z, ⟨w, k⟩, -, -, e⟩ := exists_near_parameter x t (v d).1
  refine ⟨z, by_contra fun r => m ⟨z, ⟨⟨w, k.le⟩, fun t => r (interior_subset t)⟩, e⟩, e⟩

private lemma exists_local_flow (i : ContDiff ℝ ∞ F) (x : ℝ) :
    ∃ f : Flow ℝ ℂ, LocalSolution (extensionData F d) d f (F (d, x)) := by
  obtain ⟨G, m, n⟩ := exists_local_left_inverse v i (d := d) x
  let D := fun a : ℝ × ℂ => (a.1, G a.2)
  let g := fun a : ℝ × ℂ => a.2+(F (D a)-F (d, G a.2))
  refine ⟨g, ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [] with z
    change z+(_-_) = _
    simp [D]
  · filter_upwards [continuousAt_snd.eventually n] with y e
    change ContMDiffAt _ _ _ _ _

    exact (contMDiff_snd.contMDiffAt).add (((i.contMDiff.contMDiffAt).comp y
          ((contMDiff_fst.contMDiffAt).prodMk_space
            (e.contMDiffAt.comp _ contMDiff_snd.contMDiffAt))).sub ((i.contMDiff.contMDiffAt).comp _
          (contMDiff_const.contMDiffAt.prodMk_space
            (e.contMDiffAt.comp _ contMDiff_snd.contMDiffAt))))
  filter_upwards [continuousAt_snd.eventually (local_parametrization v x m)] with a q P
  obtain ⟨s, H, Z⟩ := q P; obtain ⟨t, y⟩ := a
  change F (d, s) = y at Z; subst y
  refine ⟨?_, trivial⟩
  rw[extensionData_apply v]; unfold g; dsimp only [D]; change G (F (d, s)) = s at H; rw[H]; abel

local notation "I_" => 𝓘(ℝ,ℂ)
abbrev PlaneDiffeomorph := ℂ ≃ₘ⟮I_, I_⟯ ℂ

def IsotopicToIdIn (A : PlaneDiffeomorph) (U : Set ℂ) : Prop :=
  ∃(T : ℝ→ PlaneDiffeomorph)(S : Set ℂ), S ⊆ U ∧ IsCompact S ∧ (∀x ∉ S, ∀ t : ℝ, T t x = x) ∧ T 0 =
    Diffeomorph.refl I_ ℂ ∞ ∧ T 1 = A ∧ ContMDiff (ProductModel ℝ ℂ) I_ ∞ (fun v : ℝ ×
      ℂ => T v.1 v.2) ∧ ContMDiff (ProductModel ℝ ℂ) I_ ∞ (fun v : ℝ × ℂ => (T v.1).symm v.2)
omit v
lemma IsotopicToIdIn.trans {A B : PlaneDiffeomorph} {U} (i : IsotopicToIdIn A U)
    (j : IsotopicToIdIn B U) :
    IsotopicToIdIn (A.trans B) U := by
  obtain ⟨T, S, l, m, u, r, w, k, v⟩ := i; obtain ⟨P, Q, p, q, s, t, y, x, z⟩ := j
  refine ⟨(fun n => (T n).trans (P n)), S∪Q, union_subset l p, m.union q, fun a I n => ?_, by simp only [r, t]; rfl, by simp only [w, y], x.comp (contMDiff_fst.prodMk k), v.comp (contMDiff_fst.prodMk z)⟩
  change P n (T n _) = _; rw [u a (notMem_subset subset_union_left I), s a (notMem_subset subset_union_right I)]

lemma IsotopicToIdIn.symm {A : PlaneDiffeomorph} {U} (i : IsotopicToIdIn A U) :
    IsotopicToIdIn A.symm U := by
  obtain ⟨T, S, l, m, u, r, w, k, v⟩ := i
  exact ⟨fun t => (T t).symm, S, l, m, (fun x h t => Eq.trans (congrArg (T t).symm (u x h t).symm) ((T t).symm_apply_apply _)), by simp only [r]; rfl, by simp only [w], v, k⟩

abbrev AmbientIsotopicIn (F : ℝ×ℝ→ℂ) (U : Set ℂ) (s t : ℝ) : Prop :=
  ∃ f : PlaneDiffeomorph, IsotopicToIdIn f U ∧ ∀ x : ℝ, f (F (s, x)) = F (t, x)

lemma AmbientIsotopicIn.trans {D : ℝ×ℝ→ℂ} {U} {s t r : ℝ} (e : AmbientIsotopicIn D U s t)
    (f : AmbientIsotopicIn D U t r) :
    AmbientIsotopicIn D U s r := by
  obtain ⟨u, v, y⟩ := e; obtain ⟨a, b, c⟩ := f; exact ⟨_, v.trans b, fun x => (congrArg a (y x)).trans (c x)⟩

lemma AmbientIsotopicIn.symm {D : ℝ×ℝ→ℂ} {U} {s t : ℝ} (e : AmbientIsotopicIn D U s t) :
    AmbientIsotopicIn D U t s := by
  obtain ⟨u, v, y⟩ := e; exact ⟨u.symm, v.symm, fun x => by rw [← y x, u.symm_apply_apply]⟩

include v
private lemma eventually_ambientIsotopicIn (i : ContDiff ℝ ∞ F) (d : ℝ) (U : Set ℂ)
    (l : (extensionData F d).K ⊆ interior U) :
    ∀ᶠ t in 𝓝 d, AmbientIsotopicIn F U d t := by
  have k : range (curveAt F d) = curveAt F d '' unitIntervalSet := by
    rcases v d with ⟨p, s⟩
    apply Subset.antisymm _ (image_subset_range ..); rintro _ ⟨t, rfl⟩
    obtain ⟨m, q, -⟩ := existsUnique_add_zsmul_mem_Ico (a := (1 : ℝ)) zero_lt_one t 0
    exact ⟨_, Ico_subset_Icc_self (by simpa [unitIntervalSet] using q), p.period.zsmul m t⟩
  obtain ⟨A, W⟩ :=
    exists_jetExtension U d univ univ_mem (extensionData F d)
      (show IsCompact (range (curveAt F d)) from k.symm ▸ (isCompact_Icc.image (v d).1.cont)) l
      (fun _ ⟨x, r⟩ => r ▸ exists_local_flow v i x)
  filter_upwards [W.extends_jet] with t y
  obtain ⟨K, p, q, h⟩ := W.compact_support
  let f := fun x : ℝ => A (d+x*(t-d))
  refine ⟨_, ⟨f, K, q, p, (fun x u t => h x u _), by simpa [f] using W.start, by unfold f; congr 1; ring , ?_ , ?_ ⟩, fun x => (y (F (d, x)) (mem_range_self _)).1.trans (extensionData_apply v t x)⟩
  exacts [ W.smooth.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), W.smooth_inv.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)]

theorem ambientIsotopicIn (i : ContDiff ℝ ∞ F) {J : Set ℝ} {U : Set ℂ} (l : IsPreconnected J)
    (h : ∀x : ℝ×ℝ, x.1 ∈ J→F x ∈ interior U) (s t : ℝ) (a : s ∈ J) (b : t ∈ J) :
    AmbientIsotopicIn F U s t :=
  l.induction₂ (AmbientIsotopicIn F U) (fun d e => nhdsWithin_le_nhds
      (eventually_ambientIsotopicIn v i d U (by rintro _ ⟨x, rfl⟩; exact h _ e)))
    (fun _ _ _ _ _ _ => AmbientIsotopicIn.trans) (fun _ _ _ _ => AmbientIsotopicIn.symm) a b
omit v
theorem exists_ambient_isotopy {f g : PlaneCurve} (h : RegularlyIsotopic f g) (a : ContDiff ℝ ∞ f)
    (b : ContDiff ℝ ∞ g) :
    ∃ A : PlaneDiffeomorph, IsotopicToIdIn A univ ∧ ∀ x, A (f x) = g x := by
  obtain ⟨P, Q, R, L, H⟩ := exists_smooth_isotopy h a b
  obtain ⟨A, s, v⟩ :=
    ambientIsotopicIn R Q (U := univ) (J := unitIntervalSet) isPreconnected_Icc (by simp) 0 1
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  exact ⟨_, s, fun x => by rw [← L x 0 le_rfl, ← H x 1 le_rfl, v]⟩

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

noncomputable section
open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex Manifold

variable {f g : PlaneCurve}

lemma RegularlyIsotopic.isotopicToCircle (e : RegularlyIsotopic f g) (r : IsotopicToCircle g) :
    IsotopicToCircle f := by
 obtain ⟨g, p, q, t, e, w⟩ := r; exact ⟨g, p, q, t, e, RegularlyIsotopic.trans ‹RegularlyIsotopic f _› w⟩

theorem polygon_isotopicToCircle (e : HasEarTheorem) (n : ℕ) (i : 3 ≤ n) (c : PeriodicPartition n)
    (p : IsSimplePolygon c f) :
    IsotopicToCircle f := by
 induction n generalizing f with
 | zero => omega
 | succ n ih =>
   rcases le_or_gt n 2 with r|r
   · obtain rfl:n=2:=by omega
     exact Triangles.triangle_isotopicToCircle f c p
   obtain ⟨k, Q⟩ := e c f p (by omega)
   obtain ⟨d, g, a, w⟩ := remove_ear c f p (by omega) k Q
   exact a.isotopicToCircle (ih (by omega) d w)

include f in

lemma schoenflies_of_approximation (p : IsJordanCurve f) (c : ContDiff ℝ ∞ f)
    (d : ∀t, deriv f t ≠ 0) (e : HasEarTheorem) (A : HasPolygonalApproximation) :
   ∃ m : PlaneDiffeomorph, IsotopicToIdIn m univ ∧ m '' range f = sphere (0 : ℂ) 1 := by
 obtain ⟨n, u, g, h, r, t⟩ := A f p c d
 obtain ⟨G, T, H, k, a, v⟩ := r.isotopicToCircle (polygon_isotopicToCircle e n h u t)
 obtain ⟨m, M, F⟩ := exists_ambient_isotopy v c H
 refine ⟨m, M, ?_⟩
 rw [← a, ←range_comp]; exact congrArg range (funext F)

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped _root_.Topology ContDiff
noncomputable section

/-- Every *smooth* regular embedded loop in plane is isotopic by actual global smooth
compactly-supported motion to a round circle. -/
theorem schoenflies (f : PlaneCurve) (u : IsJordanCurve f) (c : ContDiff ℝ ∞ f)
    (p : ∀x, deriv f x ≠ 0) :
    ∃ m : PlaneDiffeomorph, IsotopicToIdIn m univ ∧ (m '' range f = sphere (0 : ℂ) 1) :=
      schoenflies_of_approximation u c p exists_ear
      PolygonalApproximation.exists_polygonal_approximation

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex Manifold
noncomputable section

namespace SmoothCurves
variable {f g : PlaneCurve}

structure IsRegularJordanCurve (f : PlaneCurve) : Prop extends IsJordanCurve f where
 smooth : ContDiff ℝ ∞ f
 deriv_ne_zero : ∀x, deriv f x ≠ 0
-- Partial smooth open chart (plane disks), uses full C∞ hypotheses incl inverse.
abbrev PlaneChart := Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ

open OpenPartialHomeomorph (univUnitBall)
open OAI.Geometry.Manifold.PartialDiffeomorph

lemma regular_comp (k : PlaneChart) (p : IsRegularJordanCurve f) (h : ∀x, f x ∈ k.source) :
    IsRegularJordanCurve (k ∘ f) := by
  have l : ContDiff ℝ ∞ (k ∘ f) :=
    contDiff_iff_contDiffAt.mpr (fun i => (k.contMDiffAt (h i)).contDiffAt.comp i
        (p.smooth.contDiffAt))
  refine ⟨ { period x := by simp only [comp_apply, p.period x], cont := l.continuous, injective_mod_period x y u v e := p.injective_mod_period _ _ u v (k.injOn_source (h x) (h y) e)}, l, fun x w => ?_⟩
  have s := (l.differentiable (by simp)).differentiableAt (x := x)
  have D := (k.symm.contMDiffAt (k.mem_target (h x))).contDiffAt.differentiableAt (by simp)
  have hx := (D.hasFDerivAt.comp_hasDerivAt x s.hasDerivAt)
  apply p.deriv_ne_zero x
  rw [show f = k.symm ∘ ((k : ℂ→ℂ) ∘ f) from funext fun i => (k.symm_apply_apply (h i)).symm,
      hx.deriv, w, map_zero]

end SmoothCurves

end

end OAI.Topology.Schoenflies
