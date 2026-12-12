import OAI.Topology.OpenCell

/-!
A proper collapse is a homeomorphism away from its exceptional fibers. Radial compression and
engulfing produce arbitrarily small open cell neighborhoods of such fibers.
-/

namespace OAI.Topology.Schoenflies.Double

open _root_.Topology Filter Set Function TopologicalSpace Metric
noncomputable section
structure CollapseMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (S : Set Y) where
 f : X → Y
 surjective : Surjective f
 proper : IsProperMap f
 inj_off : ∀ x x', f x = f x' → f x ∉ S → x = x'

namespace CollapseMap
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} (c : CollapseMap X Y S)

abbrev fiber (y : Y) := c.f ⁻¹' {y}

@[simp] theorem mem_fiber (x : X) (y : Y) : x ∈ c.fiber y ↔ c.f x = y := Iff.rfl

variable (N : Set X) (a : Y)

theorem exists_preimage_subset (oN : IsOpen N) (na : c.fiber a ⊆ N) :
  ∃ P ∈ 𝓝 a, c.f ⁻¹' P ⊆ N := by
 let P := (c.f '' Nᶜ)ᶜ
 have ap : a ∈ P := by rintro ⟨x,n,e⟩; exact n (na e)
 refine ⟨P, (c.proper.isClosedMap Nᶜ oN.isClosed_compl).isOpen_compl.mem_nhds ap, ?_⟩
 intro x hx
 by_contra h
 exact hx (mem_image_of_mem _ h)

abbrev regularPart : Set X := c.f ⁻¹' Sᶜ

abbrev restrictRegular : c.regularPart → (Sᶜ : Set Y) := (Sᶜ).restrictPreimage c.f

theorem proper_restrictRegular : IsProperMap c.restrictRegular := c.proper.restrictPreimage _

theorem bijective_restrictRegular : Bijective c.restrictRegular := by
 constructor
 · intro x y e; exact Subtype.ext (c.inj_off _ _ (congrArg Subtype.val e) x.prop)
 intro y
 obtain ⟨x, e⟩ := c.surjective y.val
 exact ⟨⟨x, mem_preimage.mpr (e ▸ y.prop)⟩, Subtype.ext e⟩

def regularHomeomorph : c.regularPart ≃ₜ (Sᶜ : Set Y) :=
 (Equiv.ofBijective _ c.bijective_restrictRegular).toHomeomorphOfContinuousClosed
   c.proper_restrictRegular.continuous
  c.proper_restrictRegular.isClosedMap

lemma apply_regularHomeomorph_symm (y : (Sᶜ : Set Y)) : c.f (c.regularHomeomorph.symm y) = y :=
 congrArg Subtype.val (c.regularHomeomorph.apply_symm_apply _)

end CollapseMap

structure IsolatingEmbedding {Y : Type*} [TopologicalSpace Y] (S : Set Y) (a : Y) where
 h : Y→Y
 openEmbedding : IsOpenEmbedding h
 eventuallyEq_id : h =ᶠ[𝓝 a] id
 isolates : ∀ y, h y ∈ S → y = a

namespace IsolatingEmbedding
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} {a : Y}
  (p : IsolatingEmbedding S a) (c : CollapseMap X Y S)

@[simp] theorem fixes : p.h a = a := p.eventuallyEq_id.eq_of_nhds

open scoped Classical in
def lift (x : X) : X := if t : c.f x = a then x else
 ((c.regularHomeomorph.symm (⟨p.h (c.f x), fun u => t (p.isolates _ u)⟩ : (Sᶜ : Set Y))) : X)

theorem lift_fixed {x : X} (e : c.f x = a) : p.lift c x = x := dite_eq_left e

theorem lift_commutes (x : X) : c.f (p.lift c x) = p.h (c.f x) := by
 unfold lift; split_ifs with e
 · rw [e, p.fixes]
 exact c.apply_regularHomeomorph_symm _

theorem lift_eq_of_image_eq {x x' : X} (e : c.f x = c.f x') (n : c.f x ≠ a) :
    p.lift c x = p.lift c x' := by
 apply c.inj_off
 · rw [lift_commutes, lift_commutes, e]
 rw [lift_commutes]; exact fun t => n (p.isolates _ t)

end IsolatingEmbedding

namespace CollapseMap
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S O : Set Y}
variable {a : Y} (c : CollapseMap X Y S) (p : IsolatingEmbedding S a)
variable (oE : IsOpen O) (aO : a ∈ O) (sE : O∩S ⊆ {a})
include aO oE sE
theorem continuous_lift [T1Space Y] : Continuous (p.lift c) := by
 apply continuous_iff_continuousAt.mpr
 intro x; by_cases e : c.f x = a
 · apply continuousAt_id.congr_of_eventuallyEq
   have q := p.eventuallyEq_id.and (oE.mem_nhds aO)
   have t := c.proper.continuous.continuousAt (x := x)
   unfold ContinuousAt at t
   rw [e] at t
   filter_upwards [t q] with z w
   rcases eq_or_ne (c.f z) a with E|E; exact p.lift_fixed c E
   exact c.inj_off _ _ ((p.lift_commutes ..).trans w.1) (by
     rw [p.lift_commutes, w.1]; exact fun s => E (sE ⟨w.2, s⟩))

 let U : Set X := c.f ⁻¹' (({a} : Set Y)ᶜ)
 let e' (x : U) : (Sᶜ : Set Y) := ⟨p.h (c.f x), fun s => x.prop (p.isolates _ s)⟩
 have v : Continuous (fun z : U => p.lift c z.val) := by
   have h (z : U) : p.lift c z.val = (c.regularHomeomorph.symm (e' z)).val := dite_eq_right z.prop
   simpa [h, Function.comp_def, e'] using (continuous_subtype_val.comp
       (c.regularHomeomorph.symm.continuous.comp
     ((p.openEmbedding.continuous.comp (c.proper.continuous.comp continuous_subtype_val)).subtype_mk
      (fun x : U => (e' x).prop))))
 have q : ContinuousOn (p.lift c) U := continuousOn_iff_continuous_domRestrict.mpr v
 exact q.continuousAt ((isOpen_compl_singleton.preimage c.proper.continuous).mem_nhds
   (x := x) e)

omit aO oE sE
abbrev liftedRange := c.f ⁻¹' range p.h

theorem isOpen_liftedRange : IsOpen (c.liftedRange p) :=
  p.openEmbedding.isOpen_range.preimage c.proper.continuous

def liftOnto (x : X) : c.liftedRange p := ⟨p.lift c x, ⟨c.f x, (p.lift_commutes c x).symm⟩⟩

include oE aO sE
theorem continuous_liftOnto [T1Space Y] : Continuous (c.liftOnto p) :=
 (c.continuous_lift p oE aO sE).subtype_mk _

omit oE aO sE in
theorem surjective_liftOnto : Surjective (c.liftOnto p) := by
 intro z
 obtain ⟨y, e⟩ := z.prop
 rcases eq_or_ne y a with h|n
 · refine ⟨z.val, Subtype.ext (p.lift_fixed c ?_)⟩
   rw [← e, h, p.fixes]
 obtain ⟨x, k⟩ := c.surjective y
 refine ⟨x, Subtype.ext (c.inj_off _ _ ((p.lift_commutes ..).trans ?_) ?_)⟩
 · rw [k, e]
 · change c.f (p.lift c x) ∉ S
   rw [p.lift_commutes, k]; exact fun t => n (p.isolates _ t)

variable [T2Space Y] [T2Space X] [CompactlyCoherentSpace (c.liftedRange p)]

theorem proper_liftOnto : IsProperMap (c.liftOnto p) := by
 refine isProperMap_iff_isCompact_preimage.mpr ⟨c.continuous_liftOnto p oE aO sE, fun {K} v => ?_⟩
 let L : Set Y := p.h ⁻¹' ((fun z : c.liftedRange p => c.f z.val) '' K)
 have l : IsCompact L := p.openEmbedding.toIsEmbedding.isCompact_iff.mpr (by
     unfold L
     rw [image_preimage_eq_of_subset (by rintro y ⟨x, h, rfl⟩; exact x.prop)]
     exact v.image (c.proper.continuous.comp continuous_subtype_val))
 refine (c.proper.isCompact_preimage l).of_isClosed_subset
   (v.isClosed.preimage (c.continuous_liftOnto p oE aO sE)) ?_
 intro x hx
 exact ⟨_, hx, p.lift_commutes c x⟩

end CollapseMap
end

end OAI.Topology.Schoenflies.Double

namespace OAI.Topology.Schoenflies.Double.RadialCompression

open _root_.Topology Filter Set Function Metric TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a d : ℝ}
variable (ha : 0 < a) (had : a < d)
noncomputable section
private def scale (a d t : ℝ) := d / (d+max 0 (t-a))
include ha had
private lemma denominator_pos (t : ℝ) : 0 < d + max 0 (t-a) :=
  add_pos_of_pos_of_nonneg (ha.trans had) (le_max_left ..)

omit ha in
private lemma lt_denominator (_ha : 0 < a) (t : ℝ) : t < d+max 0 (t-a) := by
 have := le_max_right 0 (t-a); linarith

private theorem scale_pos (t : ℝ) : 0 < scale a d t :=
  div_pos (ha.trans had) (denominator_pos ha had _)

private theorem scaled_lt_outer (t : ℝ) : scale a d t*t < d := by
 rw [scale, ← mul_div_right_comm, div_lt_iff₀ (denominator_pos ha had _)]
 exact mul_lt_mul_of_pos_left (lt_denominator had ha _) (ha.trans had)

private def compress (a d : ℝ) (x : E) := scale a d ‖x‖ • x

private theorem norm_compress (x : E) : ‖compress a d x‖ = scale a d ‖x‖ * ‖x‖ := by
 rw [compress, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos ha had _)]

private theorem compress_eq_self {x : E} (t : ‖x‖ ≤ a) : compress a d x = x := by
 rw [compress, scale, max_eq_left (by linarith), add_zero, div_self (ha.trans had).ne', one_smul]

private lemma inner_lt_scaled {t : ℝ} (e : a < t) : a < scale a d t * t := by
 unfold scale; rw [max_eq_right (sub_nonneg.mpr e.le), ← mul_div_right_comm, lt_div_iff₀ (by linarith)]
 nlinarith

private theorem compress_mem_ball (x : E) : compress a d x ∈ ball (0 : E) d := mem_ball_zero_iff.mpr
 ((norm_compress ha had _).trans_lt (scaled_lt_outer ha had _))

private def targetBall := ball (0 : E) d

private def inverseScale (y : E) := max 1 ((d-a)/(d-‖y‖))

private def expand (y : (targetBall (E := E) (d := d) : Set E)) :=
  @inverseScale E _ a d y.val • y.val

private theorem expand_compress (x : E) :
    expand (a := a) (d := d) ⟨compress a d x, compress_mem_ball ha had x⟩ = x := by
 unfold expand inverseScale; dsimp only
 rcases le_or_gt ‖x‖ a with k|k
 · rw [compress_eq_self ha had k, max_eq_left ((div_le_one (by linarith)).mpr (by linarith)),
       one_smul]
 have v : a < ‖compress a d x‖ := by rw [norm_compress ha had x]; exact inner_lt_scaled ha had k
 have m := mem_ball_zero_iff.mp (compress_mem_ball ha had x)
 rw [max_eq_right ((one_le_div (by linarith)).mpr (by linarith)), norm_compress ha had x,
   compress, scale, max_eq_right (sub_nonneg.mpr k.le), smul_smul]
 rw [show (d-a)/(d-d/(d+(‖x‖-a))*‖x‖)*(d/(d+(‖x‖-a))) = 1 from by
     field_simp [ne_of_gt (show 0 < d+(‖x‖-a) by linarith)]
     ring_nf
     field_simp [ne_of_gt (show -(d*a)+d^2>0 by nlinarith) ]; exact div_self (mul_ne_zero (ha.trans had).ne' (by linarith)),one_smul]

private theorem compress_expand (y : (targetBall (E := E) (d := d) : Set E)) :
    compress a d (expand (a := a) (d := d) y) = y.val := by
 have m := mem_ball_zero_iff.mp y.prop
 have h := (show 0 < d-‖y.val‖ by linarith)
 unfold expand inverseScale
 rcases le_or_gt ‖y.val‖ a with e|e
 · rw [max_eq_left ((div_le_one h).mpr (by linarith)), one_smul, compress_eq_self ha had e]
 have v : 1 ≤ (d-a)/(d-‖y.val‖) := (one_le_div h).mpr (by linarith)
 have u : a ≤ (d-a)/(d-‖y.val‖)*‖y.val‖ := e.le.trans (le_mul_of_one_le_left (norm_nonneg _) v)
 rw [max_eq_right v, compress, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
   max_eq_right (sub_nonneg.mpr u), smul_smul]
 rw [show d/(d+((d-a)/(d-‖y.val‖)*‖y.val‖-a))*((d-a)/(d-‖y.val‖)) = 1 from by
      have A : d + ((d-a)/(d-‖y.val‖)*‖y.val‖-a) > 0 := by nlinarith
      field_simp
      ring_nf
      field_simp [ne_of_gt (show -(d*a)+d^2>0 by nlinarith) ]; exact div_self (mul_ne_zero (ha.trans had).ne' (by linarith)),one_smul]

private def ballHomeomorph : E≃ₜ (targetBall (E := E) (d := d) : Set E) where
 toFun x := ⟨compress a d x, compress_mem_ball ha had x⟩
 invFun := expand (a := a) (d := d)
 left_inv := expand_compress ha had
 right_inv y := Subtype.ext (compress_expand ha had y)
 continuous_invFun := by
   unfold expand inverseScale; fun_prop (disch := intro x; exact (sub_pos.mpr (mem_ball_zero_iff.mp x.prop)).ne')
 continuous_toFun := by
   unfold compress scale; fun_prop (disch := intro x; exact (denominator_pos ha had _).ne')

theorem exists_embedding_into_ball (e : E) :
 ∃ k : E→E, IsOpenEmbedding k ∧ k =ᶠ[𝓝 e] id ∧ range k ⊆ ball e d := by
 let W0 := Homeomorph.addRight e; let n := ballHomeomorph (E := E) ha had; let i : targetBall (d := d) (E := E) → E := Subtype.val
 refine ⟨W0 ∘ i ∘ n ∘ W0.symm, W0.isOpenEmbedding.comp
     ((isOpen_ball.isOpenEmbedding_subtypeVal).comp
   (n.isOpenEmbedding.comp W0.symm.isOpenEmbedding)), ?_, ?_⟩
 · filter_upwards [Metric.ball_mem_nhds e ha] with y hy
   change compress a d (y+ -e) + e = y
   rw [compress_eq_self ha had
       ((by simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using (show _ from hy)) :
         ‖y+ -e‖ < a).le,
     add_assoc, neg_add_cancel, add_zero]
 rintro _ ⟨x, rfl⟩
 change compress a d (x+ -e) + e ∈ _
 have v := compress_mem_ball ha had (x-e)
 simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using v

omit ha had
variable {Y : Type*} [TopologicalSpace Y]

theorem exists_embedding_into_nhds {i : Y→E} (h : IsOpenEmbedding i) (b : Y) (U : Set Y)
    (o : U∈𝓝 b) :
 ∃ k : Y→Y, IsOpenEmbedding k ∧ k =ᶠ[𝓝 b] id ∧ range k ⊆ U := by
 obtain ⟨d, j, p⟩ := Metric.mem_nhds_iff.mp (h.image_mem_nhds.mpr o)
 obtain ⟨a, t, t'⟩ := exists_between j
 obtain ⟨k, m, l, v⟩ := exists_embedding_into_ball t t' (i b)
 let V : Y → range i := fun x => ⟨k (i x), image_subset_range i U (p (v (mem_range_self _)))⟩
 let L := h.toIsEmbedding.toHomeomorph
 let F := L.symm ∘ V
 have w (x : Y) : i (F x) = k (i x) := congrArg Subtype.val (L.apply_symm_apply (V x))
 refine ⟨F, .of_comp F h (by rw [show i ∘ F = k ∘ i from funext w]; exact m.comp h), ?_, ?_⟩
 · filter_upwards [h.continuous.continuousAt.preimage_mem_nhds l] with x u
   exact h.injective ((w x).trans u)
 rintro _ ⟨x, rfl⟩
 exact (h.injective.mem_set_image).mp (by rw [w]; exact p (v (mem_range_self _)))

end

end OAI.Topology.Schoenflies.Double.RadialCompression

namespace OAI.Topology.Schoenflies.Double.CollapseMap

open _root_.Topology TopologicalSpace Filter Set Function
variable {E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y}
namespace Descent
variable {c : CollapseMap X Y S}

theorem exists_homeomorph (H : X ≃ₜ X) (p : ∀ x, c.f x ∈ S→ H x = x) :
 ∃ J : Y≃ₜY, J ∘ c.f = c.f ∘ H := by
 let F : C(X, Y) := ⟨_, c.proper.continuous⟩
 have a : IsQuotientMap (F : X→Y) :=
   c.proper.isClosedMap.isQuotientMap c.proper.continuous c.surjective
 have v (D : X≃ₜX) (p : ∀ x, c.f x ∈ S→ D x = x) :
     ∃ L : C(Y, Y), (L : Y→Y) ∘ c.f = c.f ∘ D := by
   let G : C(X, Y) := ⟨c.f ∘ D, F.continuous.comp D.continuous⟩
   have m : FactorsThrough (G : X→Y) F := by
     intro x y e
     change c.f x = c.f y at e
     by_cases s : c.f x ∈ S
     · change c.f (D x) = c.f (D y)
       rwa [p x s, p y (e ▸ s)]
     rw [c.inj_off _ _ e s]
   exact ⟨a.lift G m, funext (DFunLike.congr_fun (a.lift_comp G m))⟩
 obtain ⟨L, l⟩ := v H p
 obtain ⟨Q, q⟩ := v H.symm (fun x s => H.symm_apply_eq.mpr (p x s).symm)
 have w(x) : L (c.f x) = c.f (H x) := congrFun l x
 have k(x) : Q (c.f x) = c.f (H.symm x) := congrFun q x
 exact ⟨{
  toFun := L
  invFun := Q
  left_inv := c.surjective.forall.mpr (fun x => by rw [w, k, H.symm_apply_apply])
  right_inv := c.surjective.forall.mpr (fun x => by rw [k, w, H.apply_symm_apply])
  continuous_toFun := L.continuous
  continuous_invFun := Q.continuous }, l⟩

end Descent
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : X≃ₜE) {l : Y→E} (land : IsOpenEmbedding l)

def HasCellBetween (_d : X≃ₜE) (K : Set X) (N : Set X) : Prop :=
 ∃ e : E→ X, IsOpenEmbedding e ∧ K ⊆ range e ∧ range e ⊆ N

variable (a : Y) (c : CollapseMap X Y S) [T2Space Y]
include land

omit [T2Space Y] in
theorem exists_isolatingEmbedding (iso : a ∉ closure (S \ {a})) (N : Set X) (oN : IsOpen N)
    (V : c.fiber a ⊆ N) :
 ∃ p : IsolatingEmbedding S a, c.liftedRange p ⊆ N := by
 obtain ⟨M, w, z⟩ := c.exists_preimage_subset N a oN V
 let U := M ∩ (closure (S\{a}))ᶜ
 have h : U ∈ 𝓝 a := inter_mem w (isClosed_closure.isOpen_compl.mem_nhds iso)
 obtain ⟨k, K, r, t⟩ := RadialCompression.exists_embedding_into_nhds land a U h
 refine ⟨⟨k, K, r, fun y s => ?_⟩, preimage_mono (t.trans inter_subset_left) |>.trans z⟩
 have : k y = a := by
   by_contra n
   exact (t (mem_range_self _)).2 (subset_closure (show k y ∈ S\{a} from ⟨s, n⟩))
 exact K.injective (this.trans r.eq_of_nhds.symm)

include d
variable [T2Space X] (c1 : CollapseMap X Y ({a} : Set Y))
/-- An exceptional fiber of a proper quotient has arbitrarily small open cell neighborhoods. -/
theorem hasCellBetween_singleton (N : Set X) (v : IsOpen N) (k : c1.fiber a ⊆ N) :
    HasCellBetween d (c1.fiber a) N := by
 let : FirstCountableTopology X := d.isEmbedding.toIsInducing.firstCountableTopology
 obtain ⟨p, w⟩ := c1.exists_isolatingEmbedding land a (by simp) N v k
 have jp : IsProperMap (c1.liftOnto p) :=
   c1.proper_liftOnto p isOpen_univ (mem_univ _) inter_subset_right
 have H : Bijective (c1.liftOnto p) := by
   refine ⟨fun x z e => ?_, c1.surjective_liftOnto p⟩
   have u : p.lift c1 x = p.lift c1 z := congrArg Subtype.val e
   have v : c1.f x = c1.f z :=
     p.openEmbedding.injective (by rw [← p.lift_commutes c1 x, u, p.lift_commutes])
   by_cases b : c1.f x = a
   · rwa [p.lift_fixed c1 b, p.lift_fixed c1 (v ▸ b)] at u
   exact c1.inj_off _ _ v b
 let e := (Equiv.ofBijective _ H).toHomeomorphOfContinuousClosed jp.continuous jp.isClosedMap
 let i : c1.liftedRange p→ X := Subtype.val
 refine ⟨i ∘ e ∘ d.symm, (c1.isOpen_liftedRange p).isOpenEmbedding_subtypeVal.comp
      (e.isOpenEmbedding.comp d.symm.isOpenEmbedding), fun x u => ?_, fun _ y => ?_⟩
 · exact ⟨d x, (by change p.lift c1 (d.symm (d x)) = x; rw [d.symm_apply_apply]; exact p.lift_fixed c1 u)⟩
 obtain ⟨y, rfl⟩ := y
 exact w ((e (d.symm y)).prop)

variable [ProperSpace E] [SigmaCompactSpace Y]
include a c1

theorem homeomorphic_of_singleton : Nonempty (Y≃ₜE) := by
 let J := c1
 apply OpenCell.nonempty_homeomorph_of_engulfing
 intro K h

 obtain ⟨r, R, B⟩ := Metric.isOpen_iff.mp land.isOpen_range (l a) (mem_range_self _)
 let u := OpenPartialHomeomorph.univBall (l a) r
 let G := land.toIsEmbedding.toHomeomorph
 let g : E→Y :=
   fun x => G.symm ⟨u x, B ((OpenPartialHomeomorph.univBall_target (l a) R) ▸ u.map_source
    (by simp [u]))⟩
 have lines (x) : l (g x) = u x := congrArg Subtype.val (G.apply_symm_apply _)
 have rg : IsOpenEmbedding g := .of_comp g land (by
   rw [show l ∘ g=u from funext lines]; exact u.isOpenEmbedding (by simp [u]))
 have ag : g 0 = a :=
   land.injective (by rw [lines, show u 0 = l a from OpenPartialHomeomorph.univBall_apply_zero ..])
 have oN := rg.isOpen_range.preimage J.proper.continuous
 obtain ⟨j, hj, wj, pj⟩ :=
   hasCellBetween_singleton d land a J _ oN (preimage_mono (singleton_subset_iff.mpr ⟨_, ag⟩))
 obtain ⟨D, q, s, -⟩ :=
   OpenCell.engulf hj d.symm.isOpenEmbedding (d.symm.surjective.range_eq ▸ subset_univ _)
    (J.proper.isCompact_preimage (isCompact_singleton (x := a))) wj (J.proper.isCompact_preimage h)
     (d.symm.surjective.range_eq ▸ subset_univ _)
 obtain ⟨T, v⟩ := Descent.exists_homeomorph (c := J) D (fun x a => s a)
 refine ⟨T.symm ∘ g, T.symm.isOpenEmbedding.comp rg, ?_⟩
 intro y hy
 obtain ⟨x, rfl⟩ := J.surjective y
 obtain ⟨t, e⟩ := pj (q (mem_preimage.mpr hy))
 exact ⟨t, T.symm_apply_eq.mpr (e.trans (congrFun v x).symm)⟩

omit [SigmaCompactSpace Y] c1
variable (b : Y) (c2 : CollapseMap X Y ({b, a} : Set Y))
/-- Either exceptional fiber has arbitrarily small open cell neighborhoods. -/
theorem hasCellBetween_pair (e : a ≠ b) (N : Set X) (v : IsOpen N) (k : c2.fiber a ⊆ N) :
    HasCellBetween d (c2.fiber a) N := by
 let : FirstCountableTopology X := d.isEmbedding.toIsInducing.firstCountableTopology
 have eq : ({b,a}:Set Y)\{a}={b} := by ext x; simp; grind
 obtain ⟨p, w⟩ := c2.exists_isolatingEmbedding land a (by rw [eq, isClosed_singleton.closure_eq]; exact e) N v k
 have jc : IsProperMap (c2.liftOnto p) :=
   c2.proper_liftOnto p (isOpen_compl_singleton (x := b)) e (by
   intro y hy
   exact (mem_insert_iff.mp hy.2).resolve_left hy.1)
 obtain ⟨x, t⟩ := c2.surjective b
 let c' : CollapseMap X (c2.liftedRange p) {c2.liftOnto p x} :=
   { f := c2.liftOnto p, proper := jc, surjective := c2.surjective_liftOnto p, inj_off := by
       intro y z u n
       have m := congrArg Subtype.val u
       change p.lift _ _ = p.lift _ _ at m
       have L : c2.f y = c2.f z :=
         p.openEmbedding.injective (by rw [← p.lift_commutes c2 y, m, p.lift_commutes])
       by_cases h : c2.f y = a
       · rwa [p.lift_fixed c2 h, p.lift_fixed c2 (L ▸ h)] at m
       refine c2.inj_off _ _ L (fun v => n ?_)
       have e := (mem_insert_iff.mp v).resolve_right h
       exact Subtype.ext (p.lift_eq_of_image_eq c2 (e.trans t.symm) h) }
 let i : c2.liftedRange p→E := d ∘ Subtype.val
 have hi : IsOpenEmbedding i :=
   d.isOpenEmbedding.comp (c2.isOpen_liftedRange p).isOpenEmbedding_subtypeVal
 let : LocallyCompactSpace (c2.liftedRange p) := hi.locallyCompactSpace

 let : SecondCountableTopology (c2.liftedRange p) :=
   Topology.IsInducing.secondCountableTopology hi.toIsEmbedding.toIsInducing
 obtain ⟨z⟩ := homeomorphic_of_singleton d hi (c2.liftOnto p x) c'
 refine ⟨Subtype.val ∘ z.symm, (c2.isOpen_liftedRange p).isOpenEmbedding_subtypeVal.comp
     z.symm.isOpenEmbedding,
   fun x u => ?_, fun x u => ?_⟩
 · refine ⟨z (c2.liftOnto p x), ?_⟩
   simp only [comp_apply, z.symm_apply_apply]
   exact p.lift_fixed c2 u
 rcases u with ⟨x, rfl⟩; exact w (z.symm x).prop

end OAI.Topology.Schoenflies.Double.CollapseMap
