module

public import OAI.Yamabe.Gauge.FredholmPair
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.EMetricSpace.Paracompact

namespace OAI

public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

namespace OperatorPair

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : Type*} {l : Filter T} {Ps Qs : T → OperatorPair G X Y}
    {P Q : OperatorPair G X Y} {B C : X →L[ℝ] G}

local notation "Id" => ContinuousLinearMap.id ℝ _

open ContinuousLinearMap

/-! ### Topology -/

theorem isEmbedding : IsEmbedding (fun P : OperatorPair G X Y => (P.L, P.D)) :=
  ⟨⟨rfl⟩, fun _ _ e => OperatorPair.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

instance : T2Space (OperatorPair G X Y) := isEmbedding.t2Space

theorem tendsto_iff : Tendsto Ps l (𝓝 P) ↔
    Tendsto (fun i => (Ps i).L) l (𝓝 P.L) ∧ Tendsto (fun i => (Ps i).D) l (𝓝 P.D) :=
  isEmbedding.isInducing.tendsto_nhds_iff.trans
    ⟨fun h => ⟨h.fst_nhds, h.snd_nhds⟩, fun h => h.1.prodMk_nhds h.2⟩

theorem continuous_L : Continuous (L (G := G) (X := X) (Y := Y)) :=
  isEmbedding.continuous.fst

theorem continuous_D : Continuous (D (G := G) (X := X) (Y := Y)) :=
  isEmbedding.continuous.snd

theorem tendsto_augment {Bs : T → X →L[ℝ] G} (hp : Tendsto Ps l (𝓝 P)) (hb : Tendsto Bs l (𝓝 B)) :
    Tendsto (fun i => (Ps i).augment (Bs i)) l (𝓝 (P.augment B)) :=
  ((prodₗᵢ ℝ).continuous.tendsto _).comp ((tendsto_iff.mp hp).2.prodMk_nhds hb)

theorem tendsto_segment {ts : T → ℝ} {t : ℝ} (hp : Tendsto Ps l (𝓝 P)) (hq : Tendsto Qs l (𝓝 Q))
    (ht : Tendsto ts l (𝓝 t)) :
    Tendsto (fun i => (Ps i).segment (Qs i) (ts i)) l (𝓝 (P.segment Q t)) := by
  rw [tendsto_iff] at hp hq ⊢
  have hs := tendsto_const_nhds (x := 1) |>.sub ht
  exact ⟨(hs.smul hp.1).add (ht.smul hq.1), (hs.smul hp.2).add (ht.smul hq.2)⟩

theorem continuous_segment [TopologicalSpace T] {ts : T → ℝ}
    (hp : Continuous Ps) (hq : Continuous Qs) (ht : Continuous ts) :
    Continuous (fun i => (Ps i).segment (Qs i) (ts i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    tendsto_segment (hp.tendsto i) (hq.tendsto i) (ht.tendsto i)

@[simp] theorem segment_zero (P Q : OperatorPair G X Y) : P.segment Q 0 = P := by simp [segment]
@[simp] theorem segment_one (P Q : OperatorPair G X Y) : P.segment Q 1 = Q := by simp [segment]

@[simp] theorem segment_self (P : OperatorPair G X Y) (t : ℝ) : P.segment P t = P := by
  simp [segment, ← add_smul]

theorem augment_apply (P : OperatorPair G X Y) (B : X →L[ℝ] G) (x : X) : P.augment B x =
    (P.D x, B x) := rfl

/-! ### Convexity -/

theorem IsLeftInverse.eq (h : P.IsLeftInverse B) : B.comp P.L = Id := ContinuousLinearMap.ext h

theorem IsLeftInverse.inj (h : P.IsLeftInverse B) : Function.Injective P.L :=
  Function.LeftInverse.injective h

theorem IsLeftInverse.adm (h : P.IsLeftInverse B) : P.Admissible B := by
  rw [Admissible, h.eq, sub_self]
  exact isCompactOperator_zero

theorem Admissible.mix (hB : P.Admissible B) (hC : P.Admissible C) (t : ℝ) : P.Admissible
    ((1 - t) • B + t • C) := by
  have e : ((1 - t) • B + t • C).comp P.L - Id =
      (1 - t) • (B.comp P.L - Id) + t • (C.comp P.L - Id) := by
    rw [add_comp, smul_comp, smul_comp, smul_sub, smul_sub, sub_add_sub_comm,
      ← add_smul, sub_add_cancel, one_smul]
  unfold Admissible at *
  rw [e]
  exact (hB.smul (1 - t)).add (hC.smul t)

theorem IsLeftInverse.mix (hB : P.IsLeftInverse B) (hC : P.IsLeftInverse C) (t : ℝ) :
    P.IsLeftInverse ((1 - t) • B + t • C) := by
  intro g
  rw [add_apply, smul_apply, smul_apply, hB, hC, ← add_smul, sub_add_cancel, one_smul]

theorem IsFredholm.exists_admissible (h : P.IsFredholm) : ∃ B, P.Admissible B :=
  h.exists_fredholm_augmentation.imp fun _ => And.left

/-! ### Continuous choice -/

private theorem continuousChoice_spec
    {R S : Type*} [MetricSpace R] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (p : R → S → Prop)
    (mix : ∀ x y z, p x y → p x z → ∀ t : ℝ, p x ((1 - t) • y + t • z))
    (loc : ∀ x y, p x y →
      ∃ f : R → S, ∀ᶠ a in 𝓝 x, p a (f a) ∧ ContinuousAt f a)
    (x : R) (hx : ∃ y, p x y) :
    (∀ᶠ a in 𝓝 x, p a (continuousChoice p a)) ∧ ContinuousAt (continuousChoice p) x := by
  classical
  let U : Set R := {x | ∃ y, p x y}
  have op (x) (hx : x ∈ U) : U ∈ 𝓝 x := by
    obtain ⟨y, hy⟩ := hx
    obtain ⟨f, hf⟩ := loc _ _ hy
    exact hf.mono fun _ h => ⟨_, h.1⟩
  suffices h : ∃ f : R → S, ∀ a, (∃ y, p a y) → p a (f a) ∧ ContinuousAt f a by
    have s := Classical.epsilon_spec h
    exact ⟨mem_of_superset (op x hx) (fun a ha => (s a ha).1), (s x hx).2⟩
  have cv (x : U) : Convex ℝ {y | p x y} := by
    intro y hy z hz s t _ _ e
    rw [eq_sub_of_add_eq e]
    exact mix _ _ _ hy hz t
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local cv (by
    intro x
    obtain ⟨y, hy⟩ := x.property
    obtain ⟨f, hf⟩ := loc x y hy
    exact ⟨_, (continuous_subtype_val.tendsto x).eventually hf, fun a => f a,
      fun a ha => (ha.2.comp continuous_subtype_val.continuousAt).continuousWithinAt,
      fun _ ha => ha.1⟩)
  let f x := if h : x ∈ U then g ⟨x,h⟩ else 0
  have hc : ContinuousOn f U := by
    have he : U.domRestrict f = ⇑g := funext fun a => dite_eq_left a.property
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact g.continuous
  refine ⟨f, fun a ha => ⟨?_, hc.continuousAt (op a ha)⟩⟩
  rw [show f a = g ⟨a,ha⟩ from dite_eq_left ha]
  exact hg ⟨a,ha⟩

section
variable [CompleteSpace G]

/-- Neumann correction of an approximate left inverse. The residuals at
nearby points are left multiples of the original residual. -/
private theorem correct (L : G →L[ℝ] X) (B : X →L[ℝ] G) :
    ∃ f : (G →L[ℝ] X) → X →L[ℝ] G, ∀ᶠ K in 𝓝 L,
      (∃ T : G →L[ℝ] G, (f K).comp K - Id = T.comp (B.comp L - Id)) ∧ ContinuousAt f K := by
  let C (K : G →L[ℝ] X) := B.comp K - (B.comp L - Id)
  let T K := Ring.inverse (C K)
  have cc : Continuous C := (continuous_id.const_clm_comp B).sub continuous_const
  have e : C L = 1 := sub_sub_cancel _ _
  have n : ∀ᶠ K in 𝓝 L, IsUnit (C K) :=
    (cc.tendsto L).eventually <| by rw [e]; exact Units.nhds 1
  refine ⟨fun K => (T K).comp B, n.mono fun K h => ⟨⟨T K, ?_⟩, ?_⟩⟩
  · rw [comp_assoc, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← comp_sub]
    exact Ring.inverse_mul_cancel _ h
  · have ct : ContinuousAt Ring.inverse (C K) := NormedRing.inverse_continuousAt h.unit
    have ct : ContinuousAt T K := ct.comp cc.continuousAt
    have cb : Continuous fun S : G →L[ℝ] G => S.comp B := continuous_id.clm_comp_const B
    exact cb.continuousAt.comp ct

theorem gaugeFixing_spec (hp : ∃ B, P.Admissible B) :
    (∀ᶠ Q in 𝓝 P, Q.Admissible Q.gaugeFixing) ∧ ContinuousAt gaugeFixing P := by
  have s := continuousChoice_spec (fun L : G →L[ℝ] X => (OperatorPair.mk L P.D).Admissible)
      (fun _ _ _ h h' => Admissible.mix h h') (by
      intro L B h
      obtain ⟨f,hf⟩ := correct L B
      refine ⟨f, ?_⟩
      filter_upwards [hf] with K hK
      obtain ⟨⟨T,e⟩,c⟩ := hK
      refine ⟨?_, c⟩
      unfold Admissible at h ⊢
      change IsCompactOperator ((f K).comp K - Id : G →L[ℝ] G)
      rw [e]
      exact h.clm_comp T) P.L hp
  have ev := (continuous_L.tendsto P).eventually s.1
  have c := s.2.comp (continuous_L.continuousAt (x := P))
  exact ⟨ev, c⟩

theorem Admissible.fix (h : P.Admissible B) : P.Admissible P.gaugeFixing :=
  (gaugeFixing_spec ⟨_, h⟩).1.self_of_nhds

theorem lift_spec (hp : ∃ B, P.IsLeftInverse B) :
    (∀ᶠ Q in 𝓝 P, Q.IsLeftInverse Q.leftInverse) ∧ ContinuousAt leftInverse P := by
  have s := continuousChoice_spec (fun L : G →L[ℝ] X => (OperatorPair.mk L P.D).IsLeftInverse)
      (fun _ _ _ h h' => IsLeftInverse.mix h h') (by
      intro L B h
      obtain ⟨f,hf⟩ := correct L B
      refine ⟨f, ?_⟩
      filter_upwards [hf] with K hK
      obtain ⟨⟨T,e⟩,c⟩ := hK
      refine ⟨?_, c⟩
      have e' : B.comp L = Id := h.eq
      rw [e', sub_self, comp_zero, sub_eq_zero] at e
      exact fun g => DFunLike.congr_fun e g) P.L hp
  have ev := (continuous_L.tendsto P).eventually s.1
  have c := s.2.comp (continuous_L.continuousAt (x := P))
  exact ⟨ev, c⟩

theorem IsLeftInverse.lift (h : P.IsLeftInverse B) : P.IsLeftInverse P.leftInverse :=
  (lift_spec ⟨_, h⟩).1.self_of_nhds

theorem IsFredholm.eventually_gaugeFixing (h : P.IsFredholm) :
    ∀ᶠ Q in 𝓝 P, Q.Admissible Q.gaugeFixing :=
  (gaugeFixing_spec h.exists_admissible).1

theorem IsFredholm.fix (h : P.IsFredholm) : P.Admissible P.gaugeFixing :=
  h.eventually_gaugeFixing.self_of_nhds

theorem IsFredholm.continuousAt_gaugeFixing (h : P.IsFredholm) :
    ContinuousAt OperatorPair.gaugeFixing P :=
  (gaugeFixing_spec h.exists_admissible).2

theorem IsFredholm.continuousAt_gaugeFixed (h : P.IsFredholm) :
    ContinuousAt OperatorPair.gaugeFixed P :=
  tendsto_augment tendsto_id h.continuousAt_gaugeFixing

end

/-! ### Comparing two rows by a shear -/

@[expose] def shear (P : OperatorPair G X Y) (B C : X →L[ℝ] G) : X →L[ℝ] X :=
  Id + P.L.comp (B - C)

theorem shear_apply (P : OperatorPair G X Y) (B C : X →L[ℝ] G) (x : X) :
    P.shear B C x = x + P.L (B x - C x) := rfl

@[simp] theorem shear_self (P : OperatorPair G X Y) (B : X →L[ℝ] G) : P.shear B B = Id := by
  rw [shear, sub_self, comp_zero, add_zero]

theorem IsLeftInverse.shear_shear (hB : P.IsLeftInverse B) (hC : P.IsLeftInverse C) (x : X) :
    P.shear C B (P.shear B C x) = x := by
  rw [shear_apply, shear_apply, map_add, hC, map_add, hB,
    add_sub_add_right_eq_sub, ← neg_sub, map_neg, ← sub_eq_add_neg, sub_add_cancel]

theorem IsLeftInverse.bijective_shear (hB : P.IsLeftInverse B) (hC : P.IsLeftInverse C) :
    Function.Bijective (P.shear B C) :=
  ⟨Function.LeftInverse.injective (hB.shear_shear hC), fun x => ⟨_, hC.shear_shear hB x⟩⟩

theorem Free.augment_shear (h : P.Free) (hC : P.IsLeftInverse C) (B : X →L[ℝ] G) (x : X) :
    P.augment C (P.shear B C x) = P.augment B x := by
  rw [shear_apply, augment_apply, map_add, h.is_complex, add_zero, map_add, hC,
    add_sub_cancel, augment_apply]

theorem compact_augment_gauge (h : IsCompactOperator (P.D.comp P.L)) (hC : P.Admissible C) :
    IsCompactOperator ((P.augment C).comp P.L - inr ℝ Y G) := by
  have e : (P.augment C).comp P.L - inr ℝ Y G =
      (inl ℝ Y G).comp (P.D.comp P.L) + (inr ℝ Y G).comp (C.comp P.L - Id) := by
    ext g
    · exact (sub_zero _).trans (add_zero _).symm
    · exact (zero_add _).symm
  rw [e]
  unfold Admissible at hC
  exact (h.clm_comp (inl ℝ Y G)).add (hC.clm_comp (inr ℝ Y G))

theorem compact_augment_shear (h : IsCompactOperator (P.D.comp P.L)) (hC : P.Admissible C)
    (B : X →L[ℝ] G) :
    IsCompactOperator ((P.augment C).comp (P.shear B C) - P.augment B) := by
  have e : P.augment B = P.augment C + (inr ℝ Y G).comp (B - C) := by
    ext x
    · exact (add_zero _).symm
    · exact (add_sub_cancel _ _).symm
  rw [e, shear, comp_add, comp_id, add_sub_add_left_eq_sub, ← comp_assoc, ← sub_comp]
  exact (compact_augment_gauge h hC).comp_clm _

open Function (Injective Surjective)

theorem Free.solve (h : P.Free) (hB : P.IsLeftInverse B) (x : X) (g : G) :
    P.augment B (x + P.L (g - B x)) = (P.D x, g) := by
  rw [augment_apply, map_add, h.is_complex, add_zero, map_add, hB, add_sub_cancel]

theorem Free.surjective_augment_iff (h : P.Free) (hB : P.IsLeftInverse B) :
    Surjective (P.augment B) ↔ Surjective P.D := by
  constructor
  · intro hs y
    obtain ⟨x, e⟩ := hs (y,0)
    exact ⟨x, congrArg Prod.fst e⟩
  · rintro hs ⟨y,g⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨_, h.solve hB x g⟩

theorem Free.injective_augment_iff (h : P.Free) (hB : P.IsLeftInverse B) :
    Injective (P.augment B) ↔ ∀ x, P.D x = 0 → ∃ g, P.L g = x := by
  constructor
  · intro hi x hx
    exact ⟨B x, hi (by rw [augment_apply, h.is_complex, hB, augment_apply, hx])⟩
  · intro hi
    refine (injective_iff_map_eq_zero (P.augment B)).2 ?_
    intro x hx
    obtain ⟨g,rfl⟩ := hi x (congrArg Prod.fst hx)
    have hz : B (P.L g) = 0 := congrArg Prod.snd hx
    rw [hB] at hz
    rw [hz, map_zero]

/-! ### Nearby modulo compact operators -/

private theorem csymm {D E : X →L[ℝ] Y} (h : IsCompactOperator (D - E)) :
    IsCompactOperator (E - D) := by
  rw [← neg_sub]
  exact h.neg

private theorem ctrans {D E F : X →L[ℝ] Y}
    (h : IsCompactOperator (D - E)) (k : IsCompactOperator (E - F)) :
    IsCompactOperator (D - F) := by
  rw [← sub_add_sub_cancel D E F]
  exact h.add k

private theorem cmix {D E : X →L[ℝ] Y} (h : IsCompactOperator (D - E)) (t : ℝ) :
    IsCompactOperator (D - ((1 - t) • D + t • E)) := by
  rw [sub_smul, one_smul, ← sub_sub, sub_sub_cancel, ← smul_sub]
  exact h.smul _

theorem Admissible.of_compact (h : P.Admissible B) (k : IsCompactOperator (P.L - Q.L)) :
    Q.Admissible B := by
  refine ctrans (csymm ?_) h
  rw [← comp_sub]
  exact k.clm_comp _

private theorem compact_replace {D : X →L[ℝ] Y} {K L : G →L[ℝ] X}
    (h : IsCompactOperator (D.comp K)) (k : IsCompactOperator (K - L)) :
    IsCompactOperator (D.comp L) := by
  rw [← sub_sub_cancel K L, comp_sub]
  exact h.sub (k.clm_comp _)

theorem segment_gauge (k : IsCompactOperator (P.L - Q.L)) (t : ℝ) :
    IsCompactOperator (P.L - (P.segment Q t).L) := cmix k t

theorem segment_compact (h : IsCompactOperator (P.D.comp P.L))
    (h' : IsCompactOperator (Q.D.comp Q.L)) (k : IsCompactOperator (P.L - Q.L)) (t : ℝ) :
    IsCompactOperator ((P.segment Q t).D.comp (P.segment Q t).L) := by
  let R := P.segment Q t
  have c : IsCompactOperator (P.L - R.L) := segment_gauge k t
  change IsCompactOperator (((1 - t) • P.D + t • Q.D).comp R.L)
  rw [add_comp, smul_comp, smul_comp]
  exact ((compact_replace h c).smul (1 - t)).add ((compact_replace h' (ctrans (csymm k) c)).smul t)

namespace AgreeModuloCompact

theorem refl (P : OperatorPair G X Y) : P.AgreeModuloCompact P := by
  constructor <;> rw [sub_self] <;> exact isCompactOperator_zero

theorem symm (h : P.AgreeModuloCompact Q) : Q.AgreeModuloCompact P := ⟨csymm h.gauge, csymm h.eqn⟩

theorem trans {R : OperatorPair G X Y} (h : P.AgreeModuloCompact Q)
    (k : Q.AgreeModuloCompact R) : P.AgreeModuloCompact R :=
  ⟨ctrans h.gauge k.gauge, ctrans h.eqn k.eqn⟩

theorem seg (h : P.AgreeModuloCompact Q) (t : ℝ) : P.AgreeModuloCompact (P.segment Q t) :=
  ⟨cmix h.gauge t, cmix h.eqn t⟩

theorem admissible_iff (h : P.AgreeModuloCompact Q) : P.Admissible B ↔ Q.Admissible B :=
  ⟨fun k => k.of_compact h.gauge, fun k => k.of_compact h.symm.gauge⟩

theorem compact (h : P.AgreeModuloCompact Q) (k : IsCompactOperator (P.D.comp P.L)) :
    IsCompactOperator (Q.D.comp Q.L) := by
  rw [← sub_sub_cancel P.D Q.D, sub_comp]
  exact (compact_replace k h.gauge).sub (h.eqn.comp_clm _)

theorem compact_iff (h : P.AgreeModuloCompact Q) :
    IsCompactOperator (P.D.comp P.L) ↔ IsCompactOperator (Q.D.comp Q.L) :=
  ⟨h.compact, h.symm.compact⟩

theorem aug (h : P.AgreeModuloCompact Q) (B : X →L[ℝ] G) :
    IsCompactOperator (P.augment B - Q.augment B) := by
  have e : P.augment B - Q.augment B = (inl ℝ Y G).comp (P.D - Q.D) := by
    ext x
    · rfl
    · exact sub_self _
  rw [e]
  exact h.eqn.clm_comp (inl ℝ Y G)

end AgreeModuloCompact

/-! ### Isomorphisms -/

namespace Iso

variable {G' X' Y' G'' X'' Y'' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup G''] [NormedSpace ℝ G'']
    [NormedAddCommGroup X''] [NormedSpace ℝ X'']
    [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']
    {P' Q' : OperatorPair G' X' Y'} {P'' : OperatorPair G'' X'' Y''}
    {x : X ≃L[ℝ] X'} {y : Y ≃L[ℝ] Y'} {g : G ≃L[ℝ] G'}
    {x' : X' ≃L[ℝ] X''} {y' : Y' ≃L[ℝ] Y''} {g' : G' ≃L[ℝ] G''}
    {B' : X' →L[ℝ] G'}

theorem refl (P : OperatorPair G X Y) : P.Iso P (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem symm (h : P.Iso P' x y g) : P'.Iso P x.symm y.symm g.symm := by
  constructor
  · intro a; apply x.injective
    rw [x.apply_symm_apply, ← h.gauge, g.apply_symm_apply]
  · intro v; apply y.injective
    rw [y.apply_symm_apply, ← h.eqn, x.apply_symm_apply]

theorem trans (h : P.Iso P' x y g) (h' : P'.Iso P'' x' y' g') :
    P.Iso P'' (x.trans x') (y.trans y') (g.trans g') :=
  ⟨fun a => (h'.gauge (g a)).trans (congrArg x' (h.gauge a)),
   fun v => (h'.eqn (x v)).trans (congrArg y' (h.eqn v))⟩

private theorem ciso {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'}
    (e : ∀ v, D' (x v) = y (D v)) (h : IsCompactOperator D) : IsCompactOperator D' := by
  have : D' = y.toContinuousLinearMap.comp (D.comp x.symm.toContinuousLinearMap) := by
    ext v
    change D' v = y (D (x.symm v))
    rw [← e, x.apply_symm_apply]
  rw [this]
  exact (h.comp_clm x.symm.toContinuousLinearMap).clm_comp y.toContinuousLinearMap

theorem compact (h : P.Iso P' x y g) (k : IsCompactOperator (P.D.comp P.L)) :
    IsCompactOperator (P'.D.comp P'.L) := by
  refine ciso (x := g) (y := y) (fun a => ?_) k
  rw [comp_apply, h.gauge, h.eqn, comp_apply]

theorem near (h : P.Iso P' x y g) (k : Q.Iso Q' x y g) (n : P.AgreeModuloCompact Q) :
    P'.AgreeModuloCompact Q' := by
  constructor
  · refine ciso (x := g) (y := x) (fun a => ?_) n.gauge
    rw [sub_apply, h.gauge, k.gauge, sub_apply, map_sub]
  · refine ciso (x := x) (y := y) (fun v => ?_) n.eqn
    rw [sub_apply, h.eqn, k.eqn, sub_apply, map_sub]

theorem seg (h : P.Iso P' x y g) (k : Q.Iso Q' x y g) (t : ℝ) :
    (P.segment Q t).Iso (P'.segment Q' t) x y g := by
  constructor <;> intro a <;>
    simp only [OperatorPair.segment, add_apply, smul_apply, map_add, map_smul,
      h.gauge, k.gauge, h.eqn, k.eqn]

theorem adm (h : P.Iso P' x y g) (hB : P.Admissible B)
    (e : ∀ v, B' (x v) = g (B v)) : P'.Admissible B' := by
  unfold Admissible at hB ⊢
  refine ciso (x := g) (y := g) (fun a => ?_) hB
  rw [sub_apply, comp_apply, h.gauge, e, sub_apply, comp_apply, id_apply, id_apply, map_sub]

theorem left (h : P.Iso P' x y g) (hB : P.IsLeftInverse B)
    (e : ∀ v, B' (x v) = g (B v)) : P'.IsLeftInverse B' := by
  intro a
  obtain ⟨a,rfl⟩ := g.surjective a
  rw [h.gauge, e, hB]

theorem inj (h : P.Iso P' x y g) (hi : Injective P.L) : Injective P'.L := by
  intro a b e
  apply g.symm.injective
  exact hi (by rw [h.symm.gauge, h.symm.gauge, e])

theorem surjective (h : P.Iso P' x y g) (hs : Surjective P.D) : Surjective P'.D := by
  intro w
  obtain ⟨v,e⟩ := hs (y.symm w)
  exact ⟨x v, by rw [h.eqn, e, y.apply_symm_apply]⟩

end Iso
end OperatorPair
end Yamabe.Gauge

end

end

end OAI
