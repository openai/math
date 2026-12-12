import Mathlib.Topology.Compactification.OnePoint.Sphere
import OAI.Geometry.ExoticSphere.SphereHomology
import OAI.Topology.HomologySphere.HomotopyEquivalence
import OAI.Topology.Schoenflies.ExceptionalFibers
import OAI.Topology.SphereRecognition

/-!
A spherical collar yields a proper map from the double to the one-point compactification of
Euclidean space. Only the fibers over zero and infinity can be exceptional.
-/

namespace OAI.Topology.Schoenflies.Double

open _root_.Topology Filter Set Function Metric Bornology TopologicalSpace

abbrev Ray := Ici (0 : ℝ)

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace RadialCollapse
variable {r : ℝ} (p : 0 < r)

def rate (r : ℝ) (t : Ray) : ℝ := (r-t.val)/r

def inward (r : ℝ) (x : UnitSphere E × Ray) : OnePoint E :=
  OnePoint.some (max 0 (rate r x.2) • x.1.val)

def outward (r : ℝ) (x : UnitSphere E × Ray) : OnePoint E := if x.2.val < r then
  OnePoint.some ((rate r x.2)⁻¹ • x.1.val) else OnePoint.infty

omit [NormedSpace ℝ E] in
@[simp] theorem norm_eq_one (x : UnitSphere E) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop

theorem continuous_inward : Continuous (@inward E _ _ r) := by
  unfold inward rate; refine OnePoint.continuous_coe.comp ?_; fun_prop
include p
private lemma rate_pos {t : Ray} (e : t.val < r) : 0 < rate r t := div_pos (sub_pos.mpr e) p

private lemma rate_le_one (t : Ray) : rate r t ≤ 1 := (div_le_one p).mpr (sub_le_self _ t.prop)

private lemma eq_zero_of_rate_eq_one (t : Ray) (e : 1 = rate r t) : t.val = 0 := by
 rw [rate, eq_div_iff (ne_of_gt p)] at e; linarith

private lemma rate_injective {t t' : Ray} (e : rate r t = rate r t') : t = t' := by
 unfold rate at e; apply Subtype.ext; have : t.val=t'.val := by field_simp at e; linarith
 exact this

theorem continuous_outward : Continuous (@outward E _ _ r) := by
 apply continuous_iff_continuousAt.mpr; intro z
 by_cases h : z.2.val < r
 · apply ContinuousAt.congr_of_eventuallyEq (f := fun z : UnitSphere E × Ray =>
     OnePoint.some ((rate r z.2)⁻¹ • z.1.val))
   · apply OnePoint.continuous_coe.continuousAt.comp
     apply ContinuousAt.smul
     · apply ContinuousAt.inv₀
       · refine Continuous.continuousAt ?_; unfold rate; fun_prop
       exact (rate_pos p h).ne'
     fun_prop
   filter_upwards [((isOpen_lt (f := fun z : UnitSphere E × Ray => z.2.val)
           (by fun_prop) continuous_const).mem_nhds h)] with x hx
   exact ite_eq_left hx
 unfold ContinuousAt Tendsto
 rw [show outward r z = OnePoint.infty from ite_eq_right h]
 apply OnePoint.hasBasis_nhds_infty.ge_iff.mpr
 intro K v
 obtain ⟨R, e⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 v.2.isBounded
 let d := max 1 (R+1)
 have b : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left ..)
 have u : R < d := lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
 have t : rate r z.2 < (1/d) := lt_of_le_of_lt
     (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h)) p.le) (by positivity)
 have c : Continuous (fun z : UnitSphere E × Ray=> rate r z.2):= by unfold rate; fun_prop
 change _ ∈ map (outward r) _
 rw [mem_map]
 have w := (isOpen_lt c (continuous_const (y := 1/d))).mem_nhds t
 filter_upwards [w] with x hx
 change outward r x ∈ OnePoint.some '' Kᶜ ∪ {OnePoint.infty}
 unfold outward; split_ifs with H
 · apply Or.inl; apply mem_image_of_mem
   intro k
   have q := mem_closedBall_zero_iff.mp (e k)
   rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by exact inv_pos.mpr (rate_pos p H)), norm_eq_one,
       mul_one] at q
   change rate r x.2 < 1/d at hx
   have I : d < (rate r x.2)⁻¹ := by
     rw [← one_div, lt_div_iff₀ (rate_pos p H), mul_comm]
     exact (lt_div_iff₀ b).mp hx
   exact q.not_gt (lt_trans u I)
 exact Or.inr rfl

@[simp] theorem outward_zero (x : UnitSphere E) :
    outward r (x, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) = OnePoint.some x.val := by
 simp [outward, p, rate, p.ne']

@[simp] theorem inward_zero (x : UnitSphere E) :
    inward r (x, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) = OnePoint.some x.val := by
 simp [inward, rate, p.ne']

theorem inward_eq_zero (x : UnitSphere E × Ray) (h : r ≤ x.2.val) :
    inward r x = OnePoint.some (0 : E) := by
 have e : rate r x.2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p.le
 unfold inward; rw [max_eq_left e, zero_smul]

omit p in
theorem outward_eq_infty (x : UnitSphere E × Ray) (h : r ≤ x.2.val) :
    outward r x = OnePoint.infty :=
  ite_eq_right h.not_gt

omit p in
private theorem lt_of_outward_ne_infty (_p : 0 < r) (x : UnitSphere E × Ray)
    (e : outward r x ≠ OnePoint.infty) :
  outward r x = OnePoint.some ((rate r x.2)⁻¹ • x.1.val) ∧ x.2.val < r := by
 by_cases h : x.2.val < r; exact ⟨ite_eq_left h, h⟩
 exact (e (outward_eq_infty x (not_lt.mp h))).elim

private theorem lt_of_inward_ne_zero (x : UnitSphere E × Ray)
    (e : inward r x ≠ OnePoint.some (0 : E)) :
  inward r x = OnePoint.some (rate r x.2 • x.1.val) ∧ x.2.val < r := by
 by_cases h : x.2.val < r
 · refine ⟨?_, h⟩; unfold inward; rw [max_eq_right (rate_pos p h).le]
 exact (e (inward_eq_zero p x (not_lt.mp h))).elim

omit p in
private theorem direction_unique {x y : UnitSphere E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (k : a • x.val = b • y.val) :
    a = b ∧ x = y := by
 have s := congrArg norm k
 rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb,
     norm_eq_one, norm_eq_one, mul_one, mul_one] at s
 rcases s with rfl
 exact ⟨rfl, Subtype.ext (smul_right_injective E ha.ne' k)⟩

theorem outward_inj {x y : UnitSphere E × Ray} (e : outward r x = outward r y)
    (n : outward r x ≠ OnePoint.infty) :
    x = y := by
 obtain ⟨Q, w⟩ := lt_of_outward_ne_infty p x n; obtain ⟨P, u⟩ := lt_of_outward_ne_infty p y (e ▸ n)
 obtain ⟨j, k⟩ :=
   direction_unique (inv_pos.mpr (rate_pos p w)) (inv_pos.mpr (rate_pos p u))
     (OnePoint.coe_injective
    (Q.symm.trans (e.trans P)))
 exact Prod.ext k (rate_injective p (inv_injective j))

theorem inward_inj {x y : UnitSphere E × Ray} (e : inward r x = inward r y)
    (n : inward r x ≠ OnePoint.some (0 : E)) :
    x = y := by
 obtain ⟨Q, w⟩ := lt_of_inward_ne_zero p x n; obtain ⟨P, u⟩ := lt_of_inward_ne_zero p y (e ▸ n)
 obtain ⟨j, k⟩ :=
   direction_unique (rate_pos p w) (rate_pos p u) (OnePoint.coe_injective
       (Q.symm.trans (e.trans P)))
 exact Prod.ext k (rate_injective p j)

omit p in
theorem inward_ne_infty (x : UnitSphere E × Ray) : inward r x ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _

theorem outward_ne_zero (x : UnitSphere E × Ray) : outward r x ≠ OnePoint.some (0 : E) := by
 by_cases n : outward r x = OnePoint.infty; rw [n]; exact OnePoint.infty_ne_coe _
 obtain ⟨Q, w⟩ := lt_of_outward_ne_infty p x n
 rw [Q]; refine OnePoint.coe_injective.ne (smul_ne_zero (inv_pos.mpr (rate_pos p w)).ne' ?_)
 exact norm_pos_iff.mp (by rw [norm_eq_one]; exact zero_lt_one)

theorem eq_of_outward_eq_inward {x y : UnitSphere E × Ray} (e : outward r x = inward r y) :
  ∃ u : UnitSphere E, x = (u, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) ∧ y =
    (u, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) := by
 obtain ⟨Q, w⟩ := lt_of_outward_ne_infty p x (e ▸ inward_ne_infty y)
 obtain ⟨P, v⟩ := lt_of_inward_ne_zero p y (e ▸ outward_ne_zero p x)
 obtain ⟨j, k⟩ :=
   direction_unique (inv_pos.mpr (rate_pos p w)) (rate_pos p v) (OnePoint.coe_injective
    (Q.symm.trans (e.trans P)))
 have R : 1 ≤ (rate r x.2)⁻¹ := (by rw [← one_div]; exact (le_div_iff₀ (rate_pos p w)).mpr (by simpa using rate_le_one p x.2))
 have s : rate r y.2 = 1 := le_antisymm (rate_le_one p _) (j ▸ R)
 rw [s, inv_eq_one] at j
 exact ⟨_, Prod.ext k (Subtype.ext (eq_zero_of_rate_eq_one p _ j.symm)),
     Prod.ext rfl (Subtype.ext (eq_zero_of_rate_eq_one p _ s.symm))⟩

def direction {x : E} (h : 0 < ‖x‖) : UnitSphere E :=
 ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr
     (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h.ne'])⟩

omit p in
private theorem norm_smul_direction {x : E} (h : 0 < ‖x‖) : ‖x‖ • (direction h).val = x := by
 rw [direction, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

theorem covered [Nonempty (UnitSphere E)] (v : OnePoint E) :
  v ∈ range (outward r)∪range (inward r) := by
 induction v using OnePoint.rec
 · exact Or.inl ⟨(Classical.arbitrary (UnitSphere E), ⟨r, p.le⟩), outward_eq_infty _ le_rfl⟩
 next x =>
   rcases le_or_gt ‖x‖ 1 with q|q
   · apply Or.inr
     by_cases b : x = 0
     · subst x; exact ⟨(Classical.arbitrary (UnitSphere E), ⟨r, p.le⟩), inward_eq_zero p _ le_rfl⟩
     let u := norm_pos_iff.mpr b
     let t := 1-‖x‖
     let y : UnitSphere E × Ray := (direction u, ⟨r*t, mul_nonneg p.le (sub_nonneg.mpr q)⟩)
     refine ⟨y, ?_⟩
     have : rate r y.2=‖x‖ := by change (r-r*(1-‖x‖))/r= _; field_simp; ring
     rw [inward, this, max_eq_right u.le, show y.1 = direction u from rfl, norm_smul_direction]
   let u := zero_lt_one.trans q
   let t := 1-‖x‖⁻¹
   have w : 0 < t := by apply sub_pos.mpr; simpa [← one_div] using one_div_lt_one_div_of_lt (zero_lt_one (α:=ℝ)) q
   let y : UnitSphere E × Ray := (direction u, ⟨r*t, (mul_pos p w).le⟩)
   refine Or.inl ⟨y, ?_⟩
   have : rate r y.2=‖x‖⁻¹:= by change (r-r*(1-‖x‖⁻¹))/r= _; field_simp; ring
   have b : y.2.val < r := by
     change r*t < r
     exact mul_lt_of_lt_one_right p (sub_lt_self _ (by positivity))
   rw [outward, ite_eq_left b, this, inv_inv, show y.1 = direction u from rfl, norm_smul_direction]

end RadialCollapse
end

end OAI.Topology.Schoenflies.Double

namespace OAI.Topology.Schoenflies.Double

open _root_.Topology Filter Set Function Metric TopologicalSpace
variable (V E : Type*) [TopologicalSpace V] [NormedAddCommGroup E]

def collarStart (x : UnitSphere E) : UnitSphere E × Ray := (x, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩)

structure SphericalCollar where
 parametrize : UnitSphere E × Ray → V
 openEmbedding : IsOpenEmbedding parametrize

variable {V E}
namespace SphericalCollar
variable (e : SphericalCollar V E)
noncomputable section
abbrev boundary : Set V := Set.range (e.parametrize ∘ collarStart E)

abbrev initialSegment (r : ℝ) : Set (UnitSphere E × Ray):= {x | x.2.val≤r}

variable [ProperSpace E]

private theorem isCompact_initialSegment (r : ℝ) : IsCompact (initialSegment (E := E) r) := by
 let A : Set (UnitSphere E):=univ; let B : Set Ray:={x|x.val≤r}
 have a : IsCompact A := by
    let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    exact isCompact_univ
 have b : IsCompact B := IsEmbedding.subtypeVal.isCompact_iff.mpr (by
     rw [show Subtype.val '' B = Icc (0 : ℝ) r from by
         ext t; constructor; rintro ⟨y, h, rfl⟩; exact ⟨y.prop, h⟩
         intro v; exact ⟨⟨t, v.1⟩, v.2, rfl⟩]; exact isCompact_Icc)
 exact (show A×ˢB = initialSegment r by ext x; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩) ▸ a.prod b

variable {T : Type*} [TopologicalSpace T] (gamma : UnitSphere E × Ray → T) (z : T)

open scoped Classical in
def extend (v : V) := if u : v ∈ range e.parametrize then gamma u.choose else z

omit [ProperSpace E] [TopologicalSpace T] in
theorem extend_apply (x) : e.extend gamma z (e.parametrize x) = gamma x := by
 have h := mem_range_self (f := e.parametrize) x
 rw [extend, dite_eq_left h, e.openEmbedding.injective h.choose_spec]

omit [ProperSpace E] [TopologicalSpace T] in
theorem extend_of_notMem {x} (h : x ∉ range e.parametrize) : e.extend gamma z x = z :=
  dite_eq_right h

variable [T2Space V]

theorem continuous_extend {r : ℝ} (g : Continuous gamma) (h : ∀ x : (UnitSphere E × Ray),
      r ≤ x.2.val → gamma x = z) :
   Continuous (e.extend gamma z) := by
 apply continuous_iff_continuousAt.mpr; intro v
 by_cases t : v ∈ range e.parametrize
 · obtain ⟨x, rfl⟩ := t
   unfold ContinuousAt Tendsto
   rw [← e.openEmbedding.map_nhds_eq x, map_map, extend_apply, show e.extend gamma z ∘
       e.parametrize = gamma from funext (fun y => extend_apply e gamma z y)]
   exact g.continuousAt
 apply (continuousAt_const (y := z)).congr_of_eventuallyEq
 filter_upwards [(isCompact_initialSegment (E := E) r|>.image
       e.openEmbedding.continuous).isClosed.isOpen_compl.mem_nhds (x := v)
     (fun u => t (image_subset_range _ _ u))] with x hx
 by_cases i : x ∈ range e.parametrize
 · obtain ⟨y, rfl⟩ := i; exact (extend_apply ..).trans (h _ (le_of_lt (lt_of_not_ge (fun j => hx (mem_image_of_mem _ j)))))
 exact extend_of_notMem _ _ _ i

variable (J : Set V)

theorem exists_disjoint_segment (k : IsCompact J) (dis : ∀ x ∈ e.boundary, x ∉ J) :
 ∃ r > 0, ∀ x : UnitSphere E × Ray, e.parametrize x ∈ J → r ≤ x.2.val := by
 let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
 let C : Set Ray := {⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩}
 obtain ⟨U, W, -, w, v, l, P⟩ :=
   generalized_tube_lemma (isCompact_univ (X := UnitSphere E)) (isCompact_singleton (x :=
    (⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ : Ray))) (k.isClosed.isOpen_compl.preimage e.openEmbedding.continuous)
    (by rintro ⟨s,t⟩ ⟨h,e'⟩
        obtain rfl : t = (⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ : Ray) := e'
        exact dis _ (show e.parametrize (collarStart E s) ∈ e.boundary from mem_range_self _))
 let m : Ray := ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
 have c : m ∈ W := l (mem_singleton _)
 obtain ⟨r, g, L⟩ := Metric.mem_nhds_iff.mp (w.mem_nhds c)
 refine ⟨r, g, fun x hx => le_of_not_gt (fun q => ?_)⟩
 apply (@P x ⟨v (mem_univ _), L ?_⟩) hx
 change dist x.2.val (0 : ℝ) < r
 rw [Real.dist_eq, sub_zero, abs_of_nonneg x.2.prop]
 exact q

end
end SphericalCollar

variable {Q : Type*} [TopologicalSpace Q]

structure Gluing (e : SphericalCollar V E) (Q : Type*) [TopologicalSpace Q] where
 left : V→Q
 right : V→Q
 closedEmbedding_left : IsClosedEmbedding left
 closedEmbedding_right : IsClosedEmbedding right
 left_eq_right_iff : ∀ x y, left x = right y ↔ x = y ∧ x ∈ e.boundary
 cover : range left∪range right = univ

namespace Gluing
variable {e : SphericalCollar V E} (j : Gluing e Q)

theorem mem_cover (q : Q) : q ∈ range j.left ∪ range j.right := j.cover ▸ mem_univ _

abbrev glue (q : Sum V V) : Q := Sum.elim j.left j.right q

theorem surjective_glue : Surjective j.glue := by
 intro q; rcases j.mem_cover q with ⟨x,rfl⟩|⟨x,rfl⟩; exact ⟨.inl _,rfl⟩; exact ⟨.inr _,rfl⟩

variable [T2Space Q] [CompactSpace V]

def glueMap : C(Sum V V, Q) :=
  ⟨j.glue, j.closedEmbedding_left.continuous.sumElim j.closedEmbedding_right.continuous⟩

theorem isQuotientMap_glueMap : IsQuotientMap (j.glueMap : Sum V V→Q) :=
  .of_surjective_continuous j.surjective_glue j.glueMap.continuous

abbrev leftInterior := j.left '' e.boundaryᶜ

omit [T2Space Q] [CompactSpace V] in
theorem leftInterior_eq_compl : j.leftInterior = (range j.right)ᶜ := by
 ext x; constructor; rintro ⟨x, w, rfl⟩ ⟨y, h⟩; exact w (((j.left_eq_right_iff _ _).mp h.symm).2)
 intro v
 obtain ⟨x, rfl⟩ := (j.mem_cover x).resolve_right v
 refine mem_image_of_mem _ (fun k => v ?_)
 exact ⟨_, ((j.left_eq_right_iff x x).mpr ⟨rfl, k⟩).symm⟩

open RadialCollapse
variable [NormedSpace ℝ E] [ProperSpace E]
variable {u : ℝ} (p : 0 < u)
noncomputable section
private abbrev northPole := @OnePoint.infty E

private abbrev southPole := OnePoint.some (0 : E)

private abbrev collapseLeft : V→OnePoint E := e.extend (outward u) northPole

private abbrev collapseRight : V→OnePoint E := e.extend (inward u) southPole

include p in
omit [T2Space Q] [CompactSpace V] in
omit [ProperSpace E] in
private lemma collapse_agrees (a b : Sum V V) (h : j.glue a = j.glue b) :
  Sum.elim (@collapseLeft V E _ _ e _ u) (@collapseRight V E _ _ e _ u) a =
    Sum.elim (@collapseLeft V E _ _ e _ u) (@collapseRight V E _ _ e _ u) b := by
 cases a with
 | inl a=>
  cases b with
  | inl b=> obtain rfl : a=b:= j.closedEmbedding_left.injective h; rfl
  | inr b=>
     obtain ⟨m, c, k⟩ := (j.left_eq_right_iff a b).mp h
     subst b; subst a
     exact (e.extend_apply _ _ _).trans ((outward_zero p c).trans ((inward_zero p c).symm.trans
           (e.extend_apply _ _ _).symm))
 | inr a=>
   cases b with
   | inr b=> obtain rfl:a=b:=j.closedEmbedding_right.injective h; rfl
   | inl b=>
     obtain ⟨m, c, k⟩ := ((j.left_eq_right_iff b a).mp h.symm)
     subst a; subst b
     exact (e.extend_apply _ _ _).trans ((inward_zero p c).trans ((outward_zero p c).symm.trans
           (e.extend_apply _ _ _).symm))

include p j in
private theorem exists_collapse : ∃ f : C(Q, OnePoint E),
  (∀ v, f (j.left v)=@collapseLeft _ _ _ _ e _ u v) ∧
    (∀ v, f (j.right v)=@collapseRight _ _ _ _ e _ u v) := by
 let : T2Space V := j.closedEmbedding_left.toIsEmbedding.t2Space
 let g : C(Sum V V, OnePoint E) :=
   ⟨_, (e.continuous_extend (outward u) northPole (continuous_outward p)
         (outward_eq_infty ·) ).sumElim
    (e.continuous_extend (inward u) southPole continuous_inward (inward_eq_zero p))⟩
 have H : FactorsThrough (g : Sum V V→OnePoint E) j.glueMap :=
   fun _ _ h => j.collapse_agrees p _ _ h
 exact ⟨j.isQuotientMap_glueMap.lift g H, fun v => DFunLike.congr_fun
     (j.isQuotientMap_glueMap.lift_comp g H) (.inl v),
     fun v => DFunLike.congr_fun (j.isQuotientMap_glueMap.lift_comp g H) (.inr v)⟩

include p j in

/-- Only the fibers over the two poles can be exceptional. -/
theorem exists_collapseMap [Nonempty (UnitSphere E)] :
    ∃ c : CollapseMap Q (OnePoint E) ({southPole, northPole} : Set (OnePoint E)),
   c.fiber northPole ⊆ j.leftInterior ∧
   (∀ x, c.f (j.left (e.parametrize (collarStart E x))) = OnePoint.some x.val) ∧
   (∀ y : V, (∀ x : UnitSphere E×Ray, e.parametrize x = y→ u ≤ x.2.val) → c.f (j.left y) =
       northPole) := by
 let : CompactSpace Q := ⟨j.surjective_glue.range_eq ▸ isCompact_range j.glueMap.continuous⟩
 obtain ⟨f, w, v⟩ := j.exists_collapse p
 have rN (x : V) : f (j.right x) ≠ northPole := by
   rw [v]; by_cases t : x ∈ range e.parametrize
   · obtain ⟨x, rfl⟩ := t; rw [show collapseRight _ = inward .. from e.extend_apply ..]; exact inward_ne_infty x
   rw [show collapseRight _ (u := u) = southPole from e.extend_of_notMem _ _ t]; exact OnePoint.coe_ne_infty _
 have lOff (x : V) (k : f (j.left x) ≠ northPole) :
     ∃ h : UnitSphere E × Ray, e.parametrize h = x ∧ f (j.left x) = outward u h := by
   by_cases t : x ∈ range e.parametrize
   · obtain ⟨x, rfl⟩ := t; exact ⟨_, rfl, (w _).trans (e.extend_apply ..)⟩
   exact (k ((w _).trans (e.extend_of_notMem _ _ t))).elim
 have rOff (x : V) (k : f (j.right x) ≠ southPole) :
     ∃ h : UnitSphere E × Ray, e.parametrize h = x ∧ f (j.right x) = inward u h := by
   by_cases t : x ∈ range e.parametrize
   · obtain ⟨x, rfl⟩ := t; exact ⟨_, rfl, (v _).trans (e.extend_apply ..)⟩
   exact (k ((v _).trans (e.extend_of_notMem _ _ t))).elim
 have cross (x y : V) (h : f (j.left x) = f (j.right y)) (n : f (j.left x) ∉
       ({southPole, northPole} : Set (OnePoint E))) :
     j.left x = j.right y := by
   have l : f (j.left x) ≠ northPole := fun k => n (k ▸ mem_insert_of_mem _ (mem_singleton _))
   have r : f (j.right y) ≠ southPole := fun k => n ((h.trans k) ▸ mem_insert _ _)
   obtain ⟨g, rfl, g1⟩ := lOff x l; obtain ⟨b, rfl, b1⟩ := rOff y r
   obtain ⟨a, rfl, rfl⟩ := eq_of_outward_eq_inward p (g1.symm.trans (h.trans b1))
   exact (j.left_eq_right_iff _ _).mpr ⟨rfl, mem_range_self (f := e.parametrize ∘ collarStart E) _⟩
 refine ⟨{ f := f
           surjective := by
             intro a; rcases RadialCollapse.covered p a with ⟨x,rfl⟩|⟨x,rfl⟩
             · exact ⟨_, (w (e.parametrize x)).trans (e.extend_apply ..)⟩
             exact ⟨_, (v (e.parametrize x)).trans (e.extend_apply ..)⟩
           proper := by

             exact f.continuous.isProperMap
           inj_off := by
             intro x y h n
             rcases j.mem_cover x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases j.mem_cover y with ⟨y,rfl⟩|⟨y,rfl⟩
             · have l : f (j.left x) ≠ northPole :=
                 fun k => n (k ▸ mem_insert_of_mem _ (mem_singleton _))
               obtain ⟨g, rfl, g1⟩ := lOff x l; obtain ⟨b, rfl, b1⟩ := lOff y (h ▸ l)
               rw [outward_inj p (g1.symm.trans (h.trans b1)) (g1 ▸ l)]
             · exact cross _ _ h n
             · exact (cross _ _ h.symm (h ▸ n)).symm
             have r : f (j.right x) ≠ southPole := fun k => n (k ▸ mem_insert _ _)
             obtain ⟨g, rfl, g1⟩ := rOff x r; obtain ⟨b, rfl, b1⟩ := rOff y (h ▸ r)
             rw [inward_inj p (g1.symm.trans (h.trans b1)) (g1 ▸ r)] }, ?_, ?_, ?_⟩
 · rw [j.leftInterior_eq_compl]
   rintro _ k ⟨x, rfl⟩; exact rN x k
 · intro x; exact (w _).trans ((e.extend_apply ..).trans (outward_zero p x))
 intro y h; by_cases s : y ∈ range e.parametrize
 · obtain ⟨x, rfl⟩ := s; exact (w _).trans ((e.extend_apply ..).trans (outward_eq_infty _ (h _ rfl)))
 exact (w _).trans (e.extend_of_notMem _ _ s)

end
end Gluing

end OAI.Topology.Schoenflies.Double
