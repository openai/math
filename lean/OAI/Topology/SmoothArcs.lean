import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.SmoothApprox
import OAI.Geometry.Manifold.LocalDiffeomorphism

/-!
A relative perturbation of an arc homotopy avoids self-intersections and prescribed curves. In
dimension at least four, ambient motions can compress a finite family of disjoint arc spines
into small neighborhoods.
-/

namespace OAI.Topology.EmbeddedArc

open Set Metric Filter Function _root_.Topology TopologicalSpace
  OAI.Geometry.Manifold.LocalDiffeomorphism
open scoped unitInterval NNReal ContDiff

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev interval := Icc (0 : ℝ) 1

abbrev trace (f : ℝ→E) := f '' interval

structure IsRegular (f : ℝ→ E) : Prop where
 smoothNear : ∀ x ∈ interval, SmoothNear f x
 deriv_ne_zero : ∀ x ∈ interval, deriv f x ≠ 0
 injOn : InjOn f interval

namespace IsRegular
variable {f : ℝ→ E} (g : AmbientDiffeo E) (p : IsRegular f)
include p
lemma continuousOn : ContinuousOn f interval :=
  fun x u => (p.smoothNear x u).continuousAt.continuousWithinAt

lemma compact_trace : IsCompact (trace f) := isCompact_Icc.image_of_continuousOn p.continuousOn

lemma map : IsRegular (g ∘ f) where
 smoothNear x k := (p.smoothNear x k).comp (g.regularAt (f x)).smoothNear
 deriv_ne_zero x k := by
   obtain ⟨A, b⟩ := (g.regularAt (f x)).deriv
   rw [(b.comp_hasDerivAt x (((p.smoothNear x k).contDiffAt.differentiableAt (by simp)).hasDerivAt)).deriv]; exact
    (EmbeddingLike.map_ne_zero_iff (f := A)).mpr (p.deriv_ne_zero x k)
 injOn := g.toHomeo.injective.comp_injOn p.injOn

private theorem exists_local_inverse [FiniteDimensional ℝ E] {x : ℝ} (u : x ∈ interval) :
    ∃ q : E→ℝ, SmoothNear q (f x) ∧ q =ᶠ[𝓝[trace f] (f x)] invFunOn f interval := by
 have z := p.smoothNear x u; let v := deriv f x
 obtain ⟨L, -, i⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr (p.deriv_ne_zero x u));
 let A : ℝ ≃L[ℝ] ℝ :=
   ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 ‖v‖ (norm_ne_zero_iff.mpr
         (p.deriv_ne_zero x u)))
 have b : RegularAt (L ∘ f) x := by
   refine ⟨z.comp (SmoothNear.of_contDiff (ContinuousLinearMap.contDiff L)), A, ?_⟩
   rw [show (A : ℝ→L[ℝ]ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (L v) from ?_]
   · exact hasDerivAt_iff_hasFDerivAt.mp (L.hasFDerivAt.comp_hasDerivAt x
         (z.contDiffAt.differentiableAt (by simp)).hasDerivAt)
   ext; rw [i]; change ‖v‖*1 = 1*‖v‖; ring
 obtain ⟨e, h, -, r, t⟩ :=
   RegularEmbeddingOn.exists_openPartialHomeomorph_nhds (K := {x})
     (⟨fun _ y => (mem_singleton_iff.mp y).symm ▸ b,
         fun _ h _ h' _ => (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp h').symm⟩)
     isCompact_singleton
 have i : x ∈ e.source := h rfl
 refine ⟨e.symm ∘ L, SmoothNear.comp (f := L) (SmoothNear.of_contDiff (ContinuousLinearMap.contDiff L)) (show SmoothNear _ (L (f x)) by rw [show L (f x) = e x from (congrFun t x).symm]; exact (r.regularAt _ (e.map_source i)).smoothNear), ?_⟩
 have K :=
   (isCompact_Icc.inter_right e.open_source.isClosed_compl).image_of_continuousOn
     (p.continuousOn.mono inter_subset_left)
 filter_upwards [nhdsWithin_le_nhds (K.isClosed.compl_mem_nhds (x := f x) (by rintro ⟨y, v, t⟩; exact v.2 ((p.injOn v.1 u t).symm ▸ i))), self_mem_nhdsWithin] with y k l
 obtain ⟨x, w, rfl⟩ := l; rw [Function.comp_apply, show L (f x) = e x from (congrFun t x).symm, e.left_inv ?_, p.injOn.leftInvOn_invFunOn w];
 exact Classical.byContradiction (fun v => k (mem_image_of_mem f (show x ∈
         interval∩ e.sourceᶜ from ⟨w, v⟩)))

theorem exists_left_inverse [FiniteDimensional ℝ E] :
    ∃ r, ContDiff ℝ ∞ r ∧ LeftInvOn r f interval := by
 obtain ⟨r, h, t⟩ := extend_on_compact p.compact_trace (f := invFunOn f interval) (fun y hy => by obtain ⟨x, u, rfl⟩ := hy; exact p.exists_local_inverse u)
 exact ⟨r, h, fun x u => (t (mem_image_of_mem _ u)).trans (p.injOn.leftInvOn_invFunOn u)⟩

end IsRegular

end

end OAI.Topology.EmbeddedArc

namespace OAI.Topology.EmbeddedArc

open Set Function Metric _root_.Topology TopologicalSpace OAI.Geometry.Manifold.LocalDiffeomorphism
  Filter
open scoped ContDiff NNReal unitInterval

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {U K : Set E}

lemma local_ambient_motion {t : ℝ} {V : ℝ → E→ E} (h : ContDiff ℝ ∞ (uncurry V)) (k : IsCompact K)
    (u : ∀x, support (V x) ⊆ K)
    (g : V t = fun _ => 0) : ∀ᶠ t' in 𝓝 t, ∃ b : AmbientDiffeo E, b.SupportedIn K ∧ ∀y,
      b y = y+V t' y := by
 let X : ℝ≥0 := 1/2
 have i : 0 < X := by unfold X; norm_num
 have V' (t' : ℝ) : ContDiff ℝ ∞ (V t') :=
   h.comp (f := fun x => (t', x)) (contDiff_const.prodMk contDiff_id)
 have v' : ContDiff ℝ ∞ (fun z : ℝ × E => fderiv ℝ (V z.1) z.2) := by
   apply ContDiff.fderiv (m:=∞) (f := fun x : ℝ × E => V x.1) _ contDiff_snd (by simp); exact
     h.comp (f := fun x : (ℝ × E) × E => (x.1.1, x.2)) ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
 let J : ℝ × E → ℝ≥0 := fun z => ‖fderiv ℝ (V z.1) z.2‖₊
 have Q : Continuous J := v'.continuous.nnnorm
 have W (y : E) : J (t,y)=0 := by dsimp only [J]; rw [g,fderiv_fun_const]; simp
 have k' (y : E) : ∀ᶠ x in 𝓝 (t,y), J x≤ X := by filter_upwards [Q.continuousAt.eventually_lt continuousAt_const (x₀:=(t,y)) (show J (t,y)<X from (W y).trans_lt i)] with x v; exact v.le
 have b : ∀ᶠ t' in 𝓝 t, ∀ y ∈ K, J (t', y) ≤ X :=
   k.eventually_forall_of_forall_eventually (fun y _ => k' y)
 filter_upwards [b] with z w
 obtain ⟨b, t⟩ :=
   AmbientDiffeo.exists_add_of_lipschitz (V' z) (K := X) (lipschitzWith_of_nnnorm_fderiv_le
       ((V' z).differentiable (by simp))
    (fun y => by
      by_cases h : y ∈ K; exact w _ h
      rw [image_eq_zero_of_notMem_tsupport (notMem_subset (Subset.trans (tsupport_fderiv_subset ℝ)
          (closure_minimal (u z) k.isClosed)) h)]; simp ) ) (by unfold X; norm_num)
 exact ⟨b, ⟨K, Subset.rfl, k, fun x d => by rw [t _, notMem_support.mp (notMem_subset (u z) d)]; simp⟩, t⟩

def AmbientEquivalent (U : Set E) (f : ℝ→ℝ→E) (x y : ℝ) :=
  ∃ p : AmbientDiffeo E, p.SupportedIn U ∧ ∀ s ∈ interval, p (f x s) = f y s

namespace AmbientEquivalent
variable {f : ℝ→ℝ→E} {a b c : ℝ} {P : Set ℝ}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma trans (d : AmbientEquivalent U f a b) (k : AmbientEquivalent U f b c) :
    AmbientEquivalent U f a c := by
 obtain ⟨p, u, i⟩ := d; obtain ⟨q, v, j⟩ := k
 exact ⟨p.trans q, u.trans v, fun x t => (show q (p _) = _ by rw [i x t, j x t])⟩

omit [Nontrivial E] in
lemma symm (d : AmbientEquivalent U f a b) : AmbientEquivalent U f b a := by
 obtain ⟨p, u, i⟩ := d; exact ⟨p.symm, u.symm, fun x d => p.toHomeo.symm_apply_eq.mpr (i x d).symm⟩

private theorem eventually_equivalent (u : IsOpen U) (k : a ∈ interval)
    (h : ∀x ∈ interval ×ˢ interval, SmoothNear (uncurry f) x)
  (d : IsRegular (f a)) (n : P ⊆ interval) (i : IsCompact P) (s : MapsTo (f a) P U)
  (q : ∀ x ∈ interval, ∀ y ∈ interval \ P, f x y = f a y) : ∀ᶠ x in 𝓝[interval] a,
    AmbientEquivalent U f a x := by
 obtain ⟨r, A, H⟩ := d.exists_left_inverse
 obtain ⟨g, G, t⟩ := extend_near_compact (isCompact_Icc.prod isCompact_Icc) h
 obtain ⟨b, b', W, B, Q, -⟩ :=
   exists_cutoff (i.image_of_continuousOn (d.continuousOn.mono n)) u (image_subset_iff.mpr s)
 let V (x : ℝ) (y : E) := b y • (g (x, r y)-g (a, r y))
 have c : ContDiff ℝ ∞ (uncurry V) := (b'.comp contDiff_snd).smul ((G.comp (contDiff_fst.prodMk
   (A.comp contDiff_snd))).sub (G.comp (contDiff_const.prodMk (A.comp contDiff_snd))))
 filter_upwards [nhdsWithin_le_nhds (local_ambient_motion (t := a) c B
       (fun x y h => subset_closure (show y ∈ support b from
   fun h' => h (show V x y=0 from by unfold V; simp [h']))) (by ext; simp [V])), self_mem_nhdsWithin] with x d E
 obtain ⟨m, w, v⟩ := d; refine ⟨m, w.mono W, fun y k0 => ?_⟩
 rw [v]; unfold V; rw [H k0, t.self_of_nhdsSet (show (x, y) ∈ _ from ⟨E, k0⟩), t.self_of_nhdsSet (show (a, y) ∈ _ from ⟨k, k0⟩)]
 dsimp only [uncurry]; by_cases D : y ∈ P; · rw [Q.self_of_nhdsSet _ (mem_image_of_mem _ D)]; simp
 rw [q x E y ⟨k0, D⟩]; simp

theorem of_homotopy (u : IsOpen U) (h : ∀ x ∈ interval ×ˢ interval, SmoothNear (uncurry f) x)
    (i : IsCompact P) (n : P ⊆ interval)
   (d : ∀ x ∈ interval, IsRegular (f x)) (L : ∀ x ∈ interval, MapsTo (f x) P U) (w : ∀ x ∈ interval,
       EqOn (f x) (f 0) (interval\P)) :
   AmbientEquivalent U f 0 1 := isPreconnected_Icc.induction₂ _
     (fun _x t => eventually_equivalent u t h (d _ t) n i (L _ t)
     (fun _y s _z m => (w _ s m).trans (w _ t m).symm)) (fun _ _ _ _ _ _ => AmbientEquivalent.trans) (fun _ _ _ _ => AmbientEquivalent.symm) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

end AmbientEquivalent

end

end OAI.Topology.EmbeddedArc

namespace OAI.Topology.EmbeddedArc

open Set Function Metric Filter _root_.Topology TopologicalSpace
  OAI.Geometry.Manifold.LocalDiffeomorphism Module
open scoped NNReal ContDiff

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev ParameterPlane := ℝ × ℝ

private def weightedParam (a : ParameterPlane→ℝ) (x : ParameterPlane) := a x * x.2

def perturb (f : ParameterPlane→E) (a : ParameterPlane→ℝ) (r : E × E) (x : ParameterPlane) :=
  f x+(a x • r.1+weightedParam a x • r.2)

namespace Perturbation
variable {f : ParameterPlane → E} {a : ParameterPlane→ℝ} (h : ContDiff ℝ ∞ f) (u : ContDiff ℝ ∞ a)
  (n : 3 < finrank ℝ E)

include h u
omit [FiniteDimensional ℝ E] in
lemma smooth_perturb (r : E × E) : ContDiff ℝ ∞ (perturb f a r) :=
  h.add ((u.smul contDiff_const).add ((u.mul contDiff_snd).smul contDiff_const))

omit [FiniteDimensional ℝ E] in
lemma smooth_family : ContDiff ℝ ∞ (uncurry (perturb f a)) :=
 (h.comp contDiff_snd).add (((u.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).add
     (((u.mul contDiff_snd).comp contDiff_snd).smul (contDiff_snd.comp contDiff_fst)))

private def arcDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ParameterPlane→E)
    (x : ParameterPlane) :=
 deriv (curry f x.1) x.2

omit u in
omit [FiniteDimensional ℝ E] in
private theorem smooth_arcDeriv : ContDiff ℝ ∞ (arcDeriv f) :=
  (show ContDiff ℝ ∞ (fun x : ParameterPlane => fderiv ℝ (curry f x.1) x.2 1) from
    ContDiff.fderiv_apply (f := fun x : ParameterPlane => curry f x.1)
      (h.comp (f := fun x : ParameterPlane × ℝ => (x.1.1, x.2))
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd contDiff_const (by simp))

omit u in
omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt (x : ParameterPlane) : HasDerivAt (curry f x.1) (arcDeriv f x) x.2 :=
 ((h.comp (f := fun y => (x.1, y)) (contDiff_const.prodMk contDiff_id)).differentiable
     (by simp)).differentiableAt.hasDerivAt

omit [FiniteDimensional ℝ E] in
private theorem arcDeriv_perturb r x :
    arcDeriv (perturb f a r) x = arcDeriv f x+(arcDeriv a x • r.1+arcDeriv
        (weightedParam a) x • r.2) :=
 ((hasDerivAt h x).add (((hasDerivAt u x).smul_const r.1).add
       ((hasDerivAt (f := weightedParam a) (u.mul contDiff_snd) x).smul_const r.2))).deriv
include n
private theorem exceptional_tangents : LowDimensional {r| ∃ x ∈ support a, deriv (curry (perturb f a r) x.1) x.2=0} := by
 refine LowDimensional.mono (lowDimensional_exceptional_params (f := fun x => -arcDeriv f x)
     (U := support a) (a := arcDeriv a) (b := arcDeriv (weightedParam a))
    (fun _ _ => ((smooth_arcDeriv h).neg.of_le (by simp)).contDiffAt) (fun _ _ => ((smooth_arcDeriv u).of_le (by simp)).contDiffAt)
    (fun _ _=> ((smooth_arcDeriv (f:=weightedParam a) (u.mul contDiff_snd)).of_le (by simp)).contDiffAt) (fun x w=> ?_) ?_) ?_
 · by_cases v : arcDeriv a x = 0
   · apply Or.inr; rw [(show arcDeriv (weightedParam a) x = _ from ((hasDerivAt u x).mul (hasDerivAt_id x.2)).deriv), v]
     simpa using (show a x ≠ 0 from w)
   exact Or.inl v
 · simp [ParameterPlane]; omega
 intro r h'; obtain ⟨x, v, e⟩ := h'; refine ⟨x, v, neg_eq_iff_add_eq_zero.mpr ?_⟩
 exact arcDeriv_perturb h u r x ▸ e

abbrev sameTime (a : ParameterPlane × ℝ) := (a.1.1, a.2)

private theorem exceptional_self_intersections : LowDimensional {r | ∃ x∈support a,∃ y : ℝ, y≠x.2 ∧ perturb f a r x=perturb f a r (x.1,y)} := by
 let W := {x : ParameterPlane × ℝ| x.1∈ support a ∧ x.2≠ x.1.2}
 let g : ContDiff ℝ 1 sameTime := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
 have Δ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ParameterPlane→ E)
     (u : ContDiff ℝ ∞ b) (x : ParameterPlane × ℝ) :
       ContDiffAt ℝ 1 (fun x : ParameterPlane×ℝ => b x.1-b (sameTime x)) x :=
    (((u.of_le (by simp)).comp contDiff_fst).sub ((u.of_le (by simp)).comp g)).contDiffAt
 have ΔR (b : ParameterPlane → ℝ) (u : ContDiff ℝ ∞ b) (x : ParameterPlane × ℝ) :
       ContDiffAt ℝ 1 (fun x : ParameterPlane×ℝ => b x.1-b (sameTime x)) x :=
    (((u.of_le (by simp)).comp contDiff_fst).sub ((u.of_le (by simp)).comp g)).contDiffAt

 refine LowDimensional.mono (lowDimensional_exceptional_params (U := W) (fun x _ => (Δ f h x).neg)
     (fun x _ => ΔR a u x) (fun x _ => ΔR (weightedParam a) (u.mul contDiff_snd) x)
     (fun x v => ?_) ?_) (fun r w => ?_)
 · rcases ne_or_eq (a x.1) (a (sameTime x)) with i|i; exact Or.inl (sub_ne_zero.mpr i)
   apply Or.inr; refine sub_ne_zero.mpr ?_; unfold weightedParam; rw [← i]; exact fun h => v.2 (mul_left_cancel₀ (show a x.1 ≠ 0 from v.1) h.symm)
 · simpa [ParameterPlane, show 1+1+1 = 3 from rfl] using n
 obtain ⟨x, v, y, w, h⟩ := w
 refine ⟨(x, y), ⟨v, w⟩, ?_⟩; replace h : f x+ _ = _ := h
 dsimp [sameTime]; rw [sub_smul, sub_smul]; grind [perturb]

private theorem exceptional_hits (K : Set E) (k : FiniteCurveUnion E K) : LowDimensional {r|∃x∈support a, perturb f a r x ∈ K} := by
 induction k with
 | empty=>
   have x : 0 < finrank ℝ (E×E) := by simp; omega
   refine LowDimensional.mono (U:={r|_}) (V:=(∅:Set (E × E))) (by rw [LowDimensional,dimH_empty]; exact Nat.cast_pos.mpr x) (by simp)
 | image_curve z y k c=>
   refine LowDimensional.mono (lowDimensional_exceptional_params (a := fun x : ParameterPlane ×
         ℝ => a x.1) (b := fun x : ParameterPlane × ℝ => weightedParam a x.1)
     (U := support a ×ˢ y) (f := fun x => z x.2-f x.1)
     (fun x v => (((c _ v.2).contDiffAt.of_le (by simp)).comp x contDiffAt_snd).sub ((h.of_le (by simp)).contDiffAt.comp x contDiffAt_fst))
     (fun x _ => (u.of_le (by simp)).contDiffAt.comp x contDiffAt_fst)
     (fun x _ => ((u.mul contDiff_snd).of_le (by simp)).contDiffAt.comp x contDiffAt_fst)
     (fun x v=> Or.inl v.1) (by simpa [ParameterPlane, show 1+1+1=3 from rfl] using n)) (fun r w=>?_)
   obtain ⟨x, v, i, k, e⟩ := w; refine ⟨(x, i), ⟨v, k⟩, sub_eq_iff_eq_add.mpr ?_⟩; rw [e, perturb, add_comm]
 | union p q H W=> exact (H.union W).mono fun r ⟨x,p,q⟩ => q.elim (fun a=> Or.inl ⟨x,p,a⟩) (fun a=> Or.inr ⟨x,p,a⟩)

theorem exists_regular_parameter (K : Set E) (k : FiniteCurveUnion E K) {N : Set (E × E)}
    (d : N∈𝓝 0) :
    ∃ r ∈ N, ∀x ∈ support a, perturb f a r x ∉ K ∧ deriv (curry (perturb f a r) x.1) x.2 ≠ 0 ∧
       ∀ y, perturb f a r x = perturb f a r (x.1, y) → x.2 = y := by
 have A :=
   (((exceptional_hits h u n K k).union (exceptional_tangents h u n)).union
       (exceptional_self_intersections h u n)).dense_compl
 obtain ⟨x, N, H⟩ := mem_closure_iff_nhds.mp (A 0) N d
 exact ⟨x, N, fun y q => ⟨fun p => H (Or.inl (Or.inl ⟨y, q, p⟩)),
       fun p => H (Or.inl (Or.inr ⟨y, q, p⟩)), fun z p =>
     Classical.byContradiction (fun t => H (Or.inr ⟨y, q, z, Ne.symm t, p⟩))⟩⟩

omit h n in
lemma deriv_sq_zero (x : ParameterPlane) (v : x ∉ support a) :
    deriv (fun y => (a (x.1, y))^2) x.2 = 0 := by
 rw [show deriv (fun y => a (x.1, y)^2) _ = _ from ((hasDerivAt u x).pow 2).deriv]; simp [Function.curry, notMem_support.mp v]

omit n in
omit [FiniteDimensional ℝ E] in
lemma unchanged_first_jet (x : ParameterPlane) (v : x ∉ support a) (r : E × E) :
    perturb f (fun x => a x^2) r x = f x ∧ deriv (curry (perturb f (fun x => a x^2) r) x.1) x.2 =
      deriv (curry f x.1) x.2 := by
 refine ⟨by simp [perturb, weightedParam, notMem_support.mp v], ?_⟩
 let g (x : ParameterPlane) := a x^2
 change arcDeriv (perturb f g r) x = _; rw [arcDeriv_perturb h (u.pow 2), (show arcDeriv (weightedParam g) x = _ from
    ((hasDerivAt (f := g) (u.pow _) x).mul (hasDerivAt_id x.2)).deriv), (show arcDeriv g x = 0 from deriv_sq_zero u x v)]
 simp [g, notMem_support.mp v, arcDeriv]

end Perturbation
end

end OAI.Topology.EmbeddedArc

namespace OAI.Topology.EmbeddedArc

open Set Function Metric Filter _root_.Topology TopologicalSpace
  OAI.Geometry.Manifold.LocalDiffeomorphism Module
open scoped NNReal ContDiff

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ParameterPlane→E}

abbrev square := interval ×ˢ interval

abbrev finalEdge := ({1} : Set ℝ) ×ˢ interval

lemma zero_mem_interval : (0 : ℝ) ∈ interval := left_mem_Icc.mpr zero_le_one

lemma one_mem_interval : (1 : ℝ) ∈ interval := right_mem_Icc.mpr zero_le_one

lemma finalEdge_subset : finalEdge ⊆ square :=
  Set.prod_mono (singleton_subset_iff.mpr one_mem_interval) Subset.rfl

lemma compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

lemma compact_finalEdge : IsCompact finalEdge := isCompact_singleton.prod isCompact_Icc

omit [NormedSpace ℝ E] in
private lemma mapsTo_of_close {S : Set ParameterPlane} {U : Set E} (s : IsCompact S) (h : IsOpen U)
    (p : MapsTo f S U) (l : ContinuousOn f S) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z : ParameterPlane→E, (∀x ∈ S, dist (z x) (f x) < ε)→ MapsTo z S U := by
 obtain ⟨r, v, q⟩ :=
   (s.image_of_continuousOn l).exists_thickening_subset_open h (image_subset_iff.mpr p)
 filter_upwards [gt_mem_nhds v] with x f' g t; intro x e
 exact q (ball_subset_thickening (mem_image_of_mem _ e) _ ((t x e).trans f'))

private lemma smooth_approx_rel (ε : ℝ) (h : 0 < ε) {S : Set ParameterPlane} (p : IsCompact S)
    (v : S ⊆ square) (c : ContinuousOn f square)
    {q : ParameterPlane→E} (d : ∀x ∈ S, SmoothNear q x) (m : EqOn f q S) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝ˢ S] q ∧ ∀x ∈ square, dist (g x) (f x) < ε := by
 let t (x : ℝ) := max 0 (min 1 x)
 let F (y : ParameterPlane) := f (t y.1,t y.2); have i x : t x ∈ interval := by simp [interval,t]
 have B : Continuous F :=
   continuousOn_univ.mp (c.comp ((show Continuous (fun y : ParameterPlane => (t y.1, t y.2)) from
   by unfold t; fun_prop).continuousOn) (fun y _ => ⟨i _,i _⟩))
 have H x (d : x ∈ square) : F x = f x := by
   have D {x : ℝ} (v : x∈ interval) : t x=x := by unfold t; rw [min_eq_right v.2,max_eq_right v.1]
   unfold F; rw [D d.1, D d.2]
 obtain ⟨z, z', j⟩ := extend_near_compact p d
 obtain ⟨g, G, w, -⟩ := B.exists_contDiff_approx ⊤ continuous_const (fun _ => h)
 obtain ⟨b, b', i, -, e, u⟩ :=
   exists_cutoff p (isOpen_lt (z'.continuous.dist B) (f := fun y => dist (z y) (F y))
       continuous_const)
   (fun x d => by change dist (z x) (F x) < ε; rw [H x (v d), j.self_of_nhdsSet d, m d, dist_self]; exact h )
 refine ⟨fun x => b x • z x+(1-b x) • g x, (b'.smul z').add ((contDiff_const.sub b').smul G), ?_,
     ?_⟩
 · filter_upwards [e, j] with x v w; simp [v, w]
 intro x d; rw [← H x d]; by_cases v : x ∈ tsupport b
 · exact (convex_ball (F x) ε) (i v) (w x) (u x).1 (sub_nonneg.mpr (u x).2) (add_sub_cancel _ _)
 simpa [image_eq_zero_of_notMem_tsupport v] using w x

variable [FiniteDimensional ℝ E] {U L B : Set E}

omit [FiniteDimensional ℝ E] in
/-- Build the initial smooth deformation, stationary at chosen collars. -/
theorem smooth_homotopy_rel {S : Set ParameterPlane} (s : IsCompact S) (z : S ⊆ square)
    {q : ParameterPlane→E} (d : ∀x ∈ S, SmoothNear q x) (m : EqOn f q S)
   (c : ContinuousOn f square) (u : MapsTo f square U) (k : IsOpen U) (w : MapsTo f finalEdge B)
     (j : IsOpen B) :
   ∃ V, ContDiff ℝ ∞ V ∧ V =ᶠ[𝓝ˢ S] q ∧ MapsTo V square U ∧ MapsTo V finalEdge B := by
 obtain ⟨r, v, t, T⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds ((mapsTo_of_close compact_square k u c).and (mapsTo_of_close compact_finalEdge j w (c.mono finalEdge_subset))))).exists
 obtain ⟨g, a, b, H⟩ := smooth_approx_rel r v s z c d m; exact ⟨g, a, b, t g H, T g (fun x d => H x (finalEdge_subset d))⟩

end

end OAI.Topology.EmbeddedArc

namespace OAI.Topology.EmbeddedArc

open Set Function Metric Filter _root_.Topology TopologicalSpace
  OAI.Geometry.Manifold.LocalDiffeomorphism Module
open scoped ContDiff NNReal unitInterval

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {f : ℝ→E} {U L Z : Set E} {P : Set ℝ}

abbrev fixedLocus (P : Set ℝ) : Set ParameterPlane := {0} ×ˢ interval ∪ interval ×ˢ P

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem mapsTo_perturbation {f : ParameterPlane→E} {z : ParameterPlane→ℝ}
    (h : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ z) {S : Set ParameterPlane} {V : Set E}
   (s : IsCompact S) (u : IsOpen V) (p : MapsTo f S V) : ∀ᶠ r in 𝓝 0,
     MapsTo (perturb f z r) S V := by
 suffices e : ∀ᶠ r in 𝓝 0, ∀y ∈ S, perturb f z r y ∈ V from e.mono (fun r v => fun _ => v _)
 refine s.eventually_forall_of_forall_eventually (fun y d' => ?_)
 exact (Perturbation.smooth_family h d).continuous.continuousAt.preimage_mem_nhds
   (x := ((0 : E × E), y))
   (u.mem_nhds (by simpa [perturb] using p d'))

theorem move_arc (p : IsRegular f) {F : ParameterPlane → E} (n : 3 < finrank ℝ E) (t : P ⊆ interval)
    (u : IsCompact P)
    (o : IsOpen U) (k : IsOpen Z) (l : FiniteCurveUnion E L)
    (fL : MapsTo f (interval \ P) Lᶜ) (c : ContinuousOn F square) (v : MapsTo F square U)
    (start : EqOn F (f ∘ Prod.snd) (fixedLocus P)) (stop : MapsTo F finalEdge Z) :
    ∃ q : AmbientDiffeo E, q.SupportedIn (U\L) ∧ MapsTo (q ∘ f) interval Z := by
 classical
 let Shield := fixedLocus P
 have I' : Shield ⊆ square :=
   union_subset (Set.prod_mono (singleton_subset_iff.mpr zero_mem_interval) Subset.rfl)
     (Set.prod_mono Subset.rfl t)
 have cc : IsCompact Shield := (isCompact_singleton.prod isCompact_Icc).union (isCompact_Icc.prod u)
 obtain ⟨G, h, H, b, T⟩ :=
   smooth_homotopy_rel cc I' (fun x y => (SmoothNear.of_contDiff contDiff_snd).comp
       (p.smoothNear _ (I' y).2)) start c v o stop k
 obtain ⟨S,U',J,K,M⟩:= exists_open_between_and_isCompact_closure cc (U:=interior {x| G x=f x.2}) isOpen_interior (subset_interior_iff_mem_nhdsSet.mpr H)
 obtain ⟨e, m, w, -⟩ := M.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
 let z (x : ParameterPlane) := e x^2; have W : ContDiff ℝ ∞ z := w.pow 2
 have Y : ∀ᶠ r in 𝓝 0, MapsTo (perturb G z r) square U ∧ MapsTo (perturb G z r) finalEdge Z :=
   (mapsTo_perturbation h W compact_square o b).and (mapsTo_perturbation h W compact_finalEdge k T)
 obtain ⟨r, h', m'⟩ := Perturbation.exists_regular_parameter h W n L l Y
 let g := Function.curry (perturb G z r); change ∀ y ∈ support z, _ at m'
 change MapsTo (perturb G z r) square U ∧ MapsTo (perturb G z r) finalEdge Z at h'
 have z0 (x : ParameterPlane) : x∉support z ↔ x∈closure S := by rw [not_congr (show x∈support z ↔ x∈support e from by simp [mem_support,z]), m]; simp
 have agree (x y) (t0 : (x, y) ∉ support z) : g x y = f y ∧ deriv (g x) y = deriv f y := by
   have t1 := K (z0 (x, y) |>.1 t0)
   obtain ⟨j, J⟩ :=
     Perturbation.unchanged_first_jet h w (x, y) (m ▸ (show (x, y) ∉
           (closure S)ᶜ from by simpa [← z0] using t0)) r
   refine ⟨j.trans (show G (x,y)= f y from (show (x,y)∈ {x| G x=f x.2} from interior_subset t1)), J.trans ?_⟩
   apply EventuallyEq.deriv_eq; exact ((show Continuous (fun y : ℝ => (x, y)) from by fun_prop).continuousAt.preimage_mem_nhds
     (mem_interior_iff_mem_nhds.mp t1))
 have d (x) (u : x ∈ interval) : IsRegular (g x) := by
   have c0 : ContDiff ℝ ∞ (g x) :=
     (Perturbation.smooth_perturb h W r).comp (f := fun y => (x, y))
       (contDiff_const.prodMk contDiff_id)
   refine ⟨fun _ _ => SmoothNear.of_contDiff c0, fun y w => ?_, fun y b z0 k e => ?_⟩
   · by_cases z : (x, y) ∈ support z
     · exact (m' _ z).2.1
     rw [(agree x y z).2]; exact p.deriv_ne_zero _ w
   by_cases t : (x, y) ∈ support z
   · exact (m' _ t).2.2 z0 e
   by_cases s : (x, z0) ∈ support z
   · exact ((m' _ s).2.2 y e.symm).symm
   exact p.injOn b k (((agree _ _ t).1.symm.trans e).trans (agree _ _ s).1)
 obtain ⟨W0, R, -, O, A, D, Z'⟩ :=
   generalized_tube_lemma isCompact_Icc u U' (show interval ×ˢ P ⊆
       S from subset_union_right.trans J)
 have A' (x) (t : x ∈ interval) : g 0 x = f x :=
   (agree 0 x ((z0 _).2 (subset_closure (J (Or.inl ⟨rfl, t⟩))))).1
 obtain ⟨q, Hw, H⟩ :=
   AmbientEquivalent.of_homotopy (f := g) (P := interval∩Rᶜ) (U := U\L) (o.sdiff l.compact.isClosed)
    (fun _ _ => SmoothNear.of_contDiff (show ContDiff ℝ ∞ _ from (Perturbation.smooth_perturb h W r : ContDiff ℝ ∞ (uncurry g)))) (isCompact_Icc.inter_right O.isClosed_compl) inter_subset_left d
    (fun x a y e => ⟨h'.1 (show (x, y) ∈ square from ⟨a, e.1⟩), by
      by_cases t : (x, y) ∈ support z; exact (m' _ t).1
      rw [(agree x y t).1]; exact fL (show y ∈ interval \ P from ⟨e.1, fun p => e.2 (D p)⟩)⟩)
    (fun x d t e => (agree _ _ ((z0 _).2 (subset_closure (Z' (show (x, t) ∈ _ from ⟨A d, Classical.byContradiction (fun y => e.2 ⟨e.1, y⟩)⟩))))).1.trans (A' _ e.1).symm)
 refine ⟨q, Hw, fun x h => ?_⟩; rw [comp_apply, ← A' x h, H x h]; exact h'.2 (show ((1 : ℝ), x) ∈ finalEdge from ⟨rfl, h⟩)

end

end OAI.Topology.EmbeddedArc

namespace OAI.Topology.EmbeddedArc

open Set Function Metric Filter _root_.Topology TopologicalSpace
  OAI.Geometry.Manifold.LocalDiffeomorphism Module
open scoped ContDiff NNReal unitInterval

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {o : E} {U V B A S : Set E}

inductive ContractibleArcGraph (U : Set E) (o : E) : Set E → Prop
 | singleton : o∈U → ContractibleArcGraph U o {o}
 | attach {K} {f : ℝ→E} (P : Set ℝ) (p : IsCompact P) (t : P⊆interval) (a : ContractibleArcGraph U o K) (h : IsRegular f)
    (k : MapsTo f (interval \ P) Kᶜ)
    (load : ∀ D : Set E, IsOpen D → K ⊆ D → ∃ F : ParameterPlane→ E, ContinuousOn F square ∧ MapsTo F square U
      ∧ EqOn F (f ∘ Prod.snd) (fixedLocus P) ∧ MapsTo F finalEdge D) : ContractibleArcGraph U o (K ∪ trace f)

namespace ContractibleArcGraph
variable (h : ContractibleArcGraph U o A)
include h
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma finiteCurveUnion : FiniteCurveUnion E A := by induction h with
  | singleton d=> exact FiniteCurveUnion.singleton _
  | attach P p t d h l T m=> exact m.union (.image_curve _ _ isCompact_Icc h.smoothNear)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma compact : IsCompact A := h.finiteCurveUnion.compact

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma base_mem : o∈ A := by induction h with
  | singleton => rfl
  | attach P x t d c l T a=> exact Or.inl a

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma image (q : AmbientDiffeo E) (u : MapsTo q U V) : ContractibleArcGraph V (q o) (q '' A) := by
 induction h with
 | singleton w=> rw [image_singleton]; exact singleton (u w)
 | @attach A f P p t d c l T a=>
   rw [image_union, trace, ←image_comp]; exact attach P p t a (c.map q)
     (fun _ d v => l d (q.toHomeo.injective.mem_set_image.mp v)) (fun D o j =>
      by obtain ⟨F,r,s,k,b⟩:=T (q ⁻¹' D) (o.preimage q.toHomeo.continuous) (image_subset_iff.mp j)
         exact ⟨q ∘ F, q.toHomeo.continuous.comp_continuousOn r, u.comp s, fun _ h => congrArg q (k h), b⟩)

theorem move_into_nhds (n : 3 < finrank ℝ E) (u : IsOpen U) (k : IsOpen B) (m : o ∈ B)
    (t : FiniteCurveUnion E S) (z : Disjoint S A) : ∃ r : AmbientDiffeo E, r.SupportedIn (U\S) ∧
      MapsTo r A B := by
 induction h with
 | singleton d=> exact ⟨_,AmbientDiffeo.supportedIn_refl,fun _ i=> by rw [mem_singleton_iff] at i; exact i ▸ m⟩
 | @attach K f P C f' g h' h T R=>
   obtain ⟨e, c, j⟩ := R (z.mono_right subset_union_left)
   have x : MapsTo e U U := fun x t => ((c.mono sdiff_subset).mem_iff x).2 t
   obtain ⟨F, b, w, p, d⟩ := T (e ⁻¹' B) (k.preimage e.toHomeo.continuous) j
   obtain ⟨r, A, D⟩ :=
     move_arc (h'.map e) (U := U) (F := e ∘ F) n f' C u k (t.union (g.finiteCurveUnion.image e))
     (by
       intro y q H; rcases H with v|v
       · change e (f y) ∈ S at v
         have A : f y = e (f y) :=
           e.toHomeo.injective (c.fixes_compl _ (x := e (f y)) (fun a => a.2 v)).symm
         exact disjoint_left.mp z v (A ▸ (Or.inr (show f y ∈ trace f from mem_image_of_mem _ q.1)))
       exact h q (e.toHomeo.injective.mem_set_image.mp v)) (e.toHomeo.continuous.comp_continuousOn b) (x.comp w)
        (fun _ h => congrArg e (p h)) (d)
   refine ⟨e.trans r, c.trans (A.mono (sdiff_subset_sdiff_right subset_union_left)), ?_⟩
   refine (MapsTo.union (t := B) ?_ ?_)
   · intro x p; change r (e x) ∈ _; rw [A.fixes_compl _ (fun d => d.2 (Or.inr (mem_image_of_mem _ p)))]; exact j p
   rintro _ ⟨x, v, rfl⟩; exact D v

end ContractibleArcGraph

end

end OAI.Topology.EmbeddedArc

namespace OAI.Topology.EmbeddedArc

open Set Function Metric _root_.Topology TopologicalSpace Filter
  OAI.Geometry.Manifold.LocalDiffeomorphism Module
open scoped ContDiff NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {U K V : Set E}

structure HasArcSpine (U K : Set E) : Prop where
 compact : IsCompact K
 inside : K ⊆ U
 graph (V : Set E) (u : IsOpen V) (k : K ⊆ V) : ∃ x t, ContractibleArcGraph U x t ∧ t ⊆ V ∧
    ∀ W : Set E, IsOpen W → t ⊆ W → ∃ q : AmbientDiffeo E, q.SupportedIn V ∧ MapsTo q K W

omit [Nontrivial E] in
private lemma supportedIn_conjugate (q m : AmbientDiffeo E) (d : m.SupportedIn ((q : E→ E)⁻¹' V)) :
    ((q.symm.trans m).trans q).SupportedIn V := by
 obtain ⟨k, s, c, D⟩ := d
 refine ⟨_, image_subset_iff.mpr s, c.image q.toHomeo.continuous, fun x v => ?_⟩
 change q (m (q.symm x)) = x; rw [D (q.symm x) (fun d => v ⟨_, d, q.toHomeo.apply_symm_apply x⟩)]; exact q.toHomeo.apply_symm_apply _

namespace HasArcSpine
variable (p : HasArcSpine U K)
include p
omit [Nontrivial E] in
lemma image (q : AmbientDiffeo E) (u : MapsTo q U V) : HasArcSpine V (q '' K) where
 compact := p.compact.image q.toHomeo.continuous
 inside := (image_mono p.inside).trans (image_subset_iff.mpr u)
 graph W v h := by
   obtain ⟨x, t, k, b, d⟩ :=
     p.graph (q.toHomeo ⁻¹' W) (v.preimage q.toHomeo.continuous) (image_subset_iff.mp h)
   refine ⟨_, _, k.image q u, image_subset_iff.mpr b, fun A s m => ?_⟩
   obtain ⟨r, m, k'⟩ :=
     d (q.toHomeo ⁻¹' A) (s.preimage q.toHomeo.continuous) (image_subset_iff.mp m)
   refine ⟨_, supportedIn_conjugate q r m, ?_⟩; rintro x ⟨y, h, rfl⟩; change q (r (q.symm (q y))) ∈ _; rw [show q.symm (q y) = y from q.toHomeo.symm_apply_apply y]; exact k' h

omit [Nontrivial E] in
lemma mono (u : U ⊆ V) : HasArcSpine V K := by
  simpa [AmbientDiffeo.refl] using (p.image (V := V) AmbientDiffeo.refl (fun _ k => u k))

end HasArcSpine
variable {ι : Type*} [Finite ι] {p : ι→Set E} (z : ∀i, HasArcSpine U (p i))
  (d : Pairwise (Disjoint on p))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma disjoint_open_expansion (c : Pairwise (Disjoint on p)) (k : ∀i, IsCompact (p i)) :
    ∃ B : ι→Set E, (∀i, IsOpen (B i)) ∧ Pairwise (Disjoint on B) ∧ ∀ i, p i ⊆ B i := by
 classical
 have A {i j : ι} (h : i ≠ j) :
     ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (thickening ε (p i)) (thickening ε (p j)) := by
   obtain ⟨x, v, g⟩ := (c h : Disjoint (p i) (p j)).exists_thickenings (k i) (k j).isClosed
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds v)] with ε d
   exact g.mono (thickening_mono d.le _) (thickening_mono d.le _)
 have v :
     ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀i j, ∀_ : i ≠ j, Disjoint (thickening ε (p i)) (thickening ε (p j)) :=
   eventually_all.mpr (fun _ => eventually_all.mpr (fun _ => eventually_all.mpr fun h => A h))
 obtain ⟨y, i, k⟩ := v.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
 exact ⟨fun i => thickening y (p i), fun _ => isOpen_thickening, fun _ _ => i _ _,
     fun _ => self_subset_thickening k _⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [Finite ι] in
private lemma finiteCurveUnion_biUnion (f : Finset ι) {t : ι→Set E}
    (v : ∀i, FiniteCurveUnion E (t i)) :
    FiniteCurveUnion E (⋃ i ∈ f, t i) := by
 classical induction f using Finset.induction_on with
 | empty=> simp [FiniteCurveUnion.empty]
 | insert x f _ a=> simp_rw [Finset.mem_insert, iUnion_iUnion_eq_or_left]; exact (v x).union a

private lemma move_disjoint_graphs (o : IsOpen U) (n : 3 < Module.finrank ℝ E) {t : ι→E}
    (c : ∀i, ContractibleArcGraph U (t i) (p i)) (B : ι→Set E)
   (v : ∀i, IsOpen (B i)) (i : ∀ j, t j ∈ B j) : Pairwise (Disjoint on p) →
   ∃ q : AmbientDiffeo E, q.SupportedIn U ∧ ∀ j, MapsTo q (p j) (B j) := by
 classical
 intro D
 let := Fintype.ofFinite ι
 suffices a :
     ∀ l : Finset ι, ∃ q : AmbientDiffeo E, q.SupportedIn U ∧ (∀j ∈ l, MapsTo q (p j) (B j)) ∧
      ∀j ∉ l, EqOn q id (p j) by
   obtain ⟨q, t, v, d⟩ := a Finset.univ; exact ⟨q, t, fun i => v _ (Finset.mem_univ _)⟩
 intro l
 induction l using Finset.induction_on with
 | empty=> exact ⟨_,AmbientDiffeo.supportedIn_refl,by simp,fun _ _ _ _=>rfl⟩
 | insert x l d a=>
   obtain ⟨q, k, u, m⟩ := a
   let l := Finset.univ.erase x
   let K := ⋃ i ∈ l, q '' p i
   have L := finiteCurveUnion_biUnion l (fun i => FiniteCurveUnion.image (c i).finiteCurveUnion q)
   have h : q '' p x=p x := by rw [image_congr (m x d),image_id]
   have g i (j : i ≠ x) : q '' p i ⊆ K :=
     subset_iUnion₂ (s := fun i (_ : i ∈ l) => q '' p i) i (Finset.mem_erase.mpr
         ⟨j, Finset.mem_univ _⟩)
   obtain ⟨r, a, b⟩ := (c x).move_into_nhds n o (v x) (i x) L (by
     rw [disjoint_iUnion_left]; intro i; rw [disjoint_iUnion_left]; intro k
     rw [← h]; exact disjoint_image_of_injective q.toHomeo.injective (D (Finset.ne_of_mem_erase k)))
   have F i (d : i ≠ x) (y : E) (v : y ∈ p i) : r (q y) = q y :=
     a.fixes_compl _ (fun t => t.2 (g i d (mem_image_of_mem _ v)))
   refine ⟨q.trans r, k.trans (a.mono sdiff_subset), fun i h y v => ?_, fun i h y v => ?_⟩
   · change r (q y)∈ _; rcases Finset.mem_insert.mp h with rfl|t
     · rw [show q y = y from m i d v]; exact b v
     rw [F i (fun e => d (e ▸ t)) y v]; exact u _ t v
   exact (F i (fun e => h (by simp [e])) y v).trans (m _ (fun u => h (Finset.mem_insert_of_mem u))
       v)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem paste_motions {O : ι→Set E} (d : Pairwise (Disjoint on O)) (q : ι→ AmbientDiffeo E)
    (u : ∀i, (q i).SupportedIn (O i)) (v : ∀ i, O i ⊆ U) :
   ∃ k : AmbientDiffeo E, k.SupportedIn U ∧ ∀ i, EqOn k (q i) (O i) := by
 classical
 let := Fintype.ofFinite ι
 suffices b :
     ∀ l : Finset ι, ∃ k : AmbientDiffeo E, k.SupportedIn U ∧ (∀i ∈ l, EqOn k (q i) (O i)) ∧
      ∀i ∉ l, EqOn k id (O i) by
   obtain ⟨k, v, w, z⟩ := b Finset.univ; exact ⟨k, v, fun i => w _ (Finset.mem_univ _)⟩
 intro s; induction s using Finset.induction_on with
 | empty=> exact ⟨_,AmbientDiffeo.supportedIn_refl,by simp,fun _ _ _ _=>rfl⟩
 | insert x s r a=>
   obtain ⟨k, m, w, z⟩ := a
   refine ⟨k.trans (q x), m.trans ((u _).mono (v _)), fun i l y d' => ?_, fun i l y d' => ?_⟩
   · change q x (k y)=_; rcases Finset.mem_insert.mp l with rfl|l
     · exact congrArg (q i) (z _ r d')
     rw [w _ l d']; exact (u _).fixes_compl _ (fun h => disjoint_left.mp (d (fun h : i = x => r (h ▸ l))) (((u i).mem_iff _).2 d') h)
   have F : k y = y := z i (fun t => l (Finset.mem_insert_of_mem t)) d'; change q x (k y) = _; rw [F]; exact
     (u _).fixes_compl _ (fun p => disjoint_left.mp (d (fun e : i = x => l (by simp [e]))) d' p)

include z

theorem compress_disjoint_spines {O : ι→Set E} (g : ∀i, IsOpen (O i)) (o : IsOpen U)
    (c : ∀ i, O i ⊆ U) (a : ∀ i, p i ⊆ O i)
   (i : Pairwise (Disjoint on O)) (n : 3 < finrank ℝ E) :
   ∃ x : ι→E, (∀ j, x j ∈ O j) ∧ ∀ S : ι→ Set E, (∀ i, IsOpen (S i)) → (∀j, x j ∈ S j) →
     ∃ r : AmbientDiffeo E, r.SupportedIn U ∧ ∀ j, MapsTo r (p j) (S j) := by
 choose x t P W F using fun i => (z i).graph (O i) (g i) (a i)
 refine ⟨x, fun j => W _ (P j).base_mem, fun B v w => ?_⟩
 obtain ⟨q, r, h⟩ :=
   move_disjoint_graphs o n P B v w (fun l m e => (i e : Disjoint (O l) (O m)).mono (W _) (W _))
 choose d y p using fun j => F j (q.toHomeo ⁻¹' B j) ((v j).preimage q.toHomeo.continuous) (h j)
 obtain ⟨R, f, D⟩ := paste_motions i d y c
 exact ⟨R.trans q, f.trans r, fun j x e => by change q (R x) ∈ _; rw [D j (a j e)]; exact p j e⟩

end

end OAI.Topology.EmbeddedArc
