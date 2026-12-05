module

public import OAI.Yamabe.Gauge.ContinuousGaugeFixing
public import OAI.Analysis.Fredholm.CompactOperators
public import OAI.Analysis.Fredholm.QuasiIsomorphism
import Mathlib.Analysis.LocallyConvex.HahnBanach

namespace OAI

public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

namespace OperatorPair

open ContinuousLinearMap
open Function (Bijective Injective Surjective)
local notation "Id" => ContinuousLinearMap.id ℝ _

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P Q : OperatorPair G X Y} {B C : X →L[ℝ] G}

/-! ### Free pairs and exact gauge fixing -/

/-- An injective operator admitting a left inverse modulo compact operators
admits a true left inverse. -/
theorem exists_leftInverse [CompleteSpace G] {L : G →L[ℝ] X}
    (h : IsCompactOperator (B.comp L - Id : G →L[ℝ] G)) (hi : Injective L) :
    ∃ C : X →L[ℝ] G, ∀ g, C (L g) = g := by
  -- Augment B L (already Fredholm) by a finite-dimensional row
  -- factoring through L so as to make an injection.
  let T := B.comp L
  have hf : T.IsFredholm := isFredholm_id.of_compact_sub h
  have := hf.ker_finiteDimensional
  let V := T.ker.map L.toLinearMap
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨R,hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  have inj : Injective (T.prod (R.comp L)) := by
    refine (injective_iff_map_eq_zero _).mpr (fun g e => hi ?_)
    have hv : L g ∈ V := ⟨g, congrArg Prod.fst e, rfl⟩
    have he : R (L g) = 0 := congrArg Prod.snd e
    rw [map_zero]
    exact congrArg Subtype.val ((hR ⟨L g, hv⟩).symm.trans he)
  obtain ⟨S,hS⟩ := (hf.prod _).exists_leftInverse inj
  exact ⟨S.comp (B.prod R), hS⟩

section
variable [CompleteSpace G]

theorem IsFredholm.left_inverse (h : P.IsFredholm) (hi : Injective P.L) :
    P.IsLeftInverse P.leftInverse :=
  (lift_spec (P := P) (exists_leftInverse h.fix hi)).1.self_of_nhds

theorem Free.lift (h : P.Free) : P.IsLeftInverse P.leftInverse :=
    h.fredholm.left_inverse h.gauge_injective

theorem Free.continuousAt_lift (h : P.Free) : ContinuousAt OperatorPair.leftInverse P :=
  (lift_spec ⟨_, h.lift⟩).2

end

/-! ### Independence of gauge-fixing row -/

/-- Key trick: the operators I + LA and I + AL are quasi-isomorphic via L. -/
private theorem swap (L : G →L[ℝ] X) (A : X →L[ℝ] G) :
    (Id + A.comp L).IsQuasiIso (Id + L.comp A) L L := by
  apply IsQuasiIso.of_cone
  · exact fun g => (map_add L g (A (L g))).symm
  · intro g e z
    change g + A (L g) = 0 at e
    rwa [z, map_zero, add_zero] at e
  · intro x g e
    change x + L (A x) = L g at e
    have hx : L (g - A x) = x := by rw [map_sub, ← e, add_sub_cancel_right]
    exact ⟨g - A x, by rw [add_apply, id_apply, comp_apply, hx, sub_add_cancel], hx⟩
  · exact fun x => ⟨-A x, x, by rw [map_neg, add_apply, id_apply, comp_apply]; abel⟩

theorem Admissible.fredholm_shear [CompleteSpace G] (hB : P.Admissible B) (hC : P.Admissible C) :
    (P.shear B C).IsFredholm ∧ (P.shear B C).index = 0 := by
  have k : IsCompactOperator ((B - C).comp P.L) := by
    rw [sub_comp, ← sub_sub_sub_cancel_right (B.comp P.L) (C.comp P.L) Id]
    unfold Admissible at hB hC
    exact hB.sub hC
  have q := swap P.L (B - C)
  rw [shear, ← q.isFredholm_iff, ← q.index_eq]
  exact ⟨isFredholm_id.add_compact k,
    (isFredholm_id.index_add_compact k).trans index_id⟩

section
variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]

theorem IsFredholm.augmentation_fredholm (h : P.IsFredholm) (hC : P.Admissible C) :
    (P.augment C).IsFredholm := by
  obtain ⟨B,hB,hf⟩ := h.exists_fredholm_augmentation
  exact (hB.fredholm_shear hC).1.comp_right_iff.mp
    (hf.of_compact_sub (compact_augment_shear h.compact hC B))

theorem IsFredholm.gaugeFixed_fredholm (h : P.IsFredholm) : P.gaugeFixed.IsFredholm :=
    h.augmentation_fredholm h.fix

theorem IsFredholm.index_augment (h : P.IsFredholm) (hC : P.Admissible C) :
    (P.augment C).index = P.index := by
  obtain ⟨hs,i⟩ := h.fix.fredholm_shear hC
  have e := h.gaugeFixed_fredholm.index_eq_of_compact_sub (compact_augment_shear h.compact hC P.gaugeFixing)
  rw [(h.augmentation_fredholm hC).index_comp hs, i, add_zero] at e
  exact e

theorem isFredholm_iff (hc : IsCompactOperator (P.D.comp P.L)) (hB : P.Admissible B) :
    P.IsFredholm ↔ (P.augment B).IsFredholm :=
  ⟨fun h => h.augmentation_fredholm hB, fun hf => ⟨hc, B, hB, hf⟩⟩

theorem Free.bijective_augment (h : P.Free) (hB : P.IsLeftInverse B) (i : P.index = 0)
    (hs : Surjective P.D) : Bijective (P.augment B) :=
  (h.fredholm.augmentation_fredholm hB.adm).bijective_of_surjective ((h.fredholm.index_augment hB.adm).trans i)
    ((h.surjective_augment_iff hB).mpr hs)

theorem Free.surjective_iff (h : P.Free) (i : P.index = 0) :
    Surjective P.D ↔ ∀ x, P.D x = 0 → ∃ g, P.L g = x := by
  rw [← h.surjective_augment_iff h.lift, ← h.injective_augment_iff h.lift]
  exact ((h.fredholm.augmentation_fredholm h.lift.adm).injective_iff_surjective
    ((h.fredholm.index_augment h.lift.adm).trans i)).symm

/-! ### Behavior in families -/

theorem IsFredholm.eventually_index (h : P.IsFredholm) : ∀ᶠ Q in 𝓝 P, Q.index = P.index :=
  (h.continuousAt_gaugeFixed.tendsto.eventually h.gaugeFixed_fredholm.eventually).mono fun _ k => k.2

theorem IsFredholm.eventually (h : P.IsFredholm) :
    ∀ᶠ Q in 𝓝 P, IsCompactOperator (Q.D.comp Q.L) → Q.IsFredholm ∧ Q.index = P.index := by
  filter_upwards [h.continuousAt_gaugeFixed.tendsto.eventually h.gaugeFixed_fredholm.eventually,
    h.eventually_gaugeFixing] with Q hf hB hc
  exact ⟨⟨hc, Q.gaugeFixing, hB, hf.1⟩, hf.2⟩

end

theorem compact_of_zero (hz : ∀ g, P.D (P.L g) = 0) : IsCompactOperator (P.D.comp P.L) := by
  rw [show P.D.comp P.L = 0 from ContinuousLinearMap.ext hz]
  exact isCompactOperator_zero

section
variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]

theorem Free.eventually (h : P.Free) :
    ∀ᶠ Q in 𝓝 P, (∀ g, Q.D (Q.L g) = 0) → Q.Free := by
  filter_upwards [h.fredholm.eventually, (lift_spec ⟨_, h.lift⟩).1] with Q hg hb hz
  exact ⟨(hg (compact_of_zero hz)).1, hz, hb.inj⟩

theorem Free.eventually_surjective (h : P.Free) (hs : Surjective P.D) :
    ∀ᶠ Q in 𝓝 P, Surjective Q.D := by
  have ha := (h.fredholm.augmentation_fredholm h.lift.adm).eventually_surjective
    ((h.surjective_augment_iff h.lift).mpr hs)
  filter_upwards [(tendsto_augment tendsto_id tendsto_const_nhds).eventually ha] with Q hQ y
  obtain ⟨x, e⟩ := hQ (y,0)
  exact ⟨x, congrArg Prod.fst e⟩

variable {T : Type*} [TopologicalSpace T] {Ps : T → OperatorPair G X Y}

theorem index_constantOn {s : Set T} (hs : IsPreconnected s) (hc : ContinuousOn Ps s)
    (hg : ∀ t ∈ s, (Ps t).IsFredholm) {u v : T} (hu : u ∈ s) (hv : v ∈ s) :
    (Ps u).index = (Ps v).index :=
  ContinuousLinearMap.index_constantOn (f := fun t => (Ps t).gaugeFixed) hs
    (fun t ht => (hg t ht).continuousAt_gaugeFixed.comp_continuousWithinAt (hc t ht))
    (fun t ht => (hg t ht).gaugeFixed_fredholm) hu hv

theorem index_constant [PreconnectedSpace T] (hc : Continuous Ps)
    (hg : ∀ t, (Ps t).IsFredholm) (u v : T) : (Ps u).index = (Ps v).index :=
  index_constantOn isPreconnected_univ hc.continuousOn (fun t _ => hg t)
    (Set.mem_univ u) (Set.mem_univ v)

/-! ### Compact perturbations -/

theorem AgreeModuloCompact.fredholm (h : P.AgreeModuloCompact Q) (hp : P.IsFredholm) : Q.IsFredholm :=
  ⟨h.compact hp.compact, P.gaugeFixing, h.admissible_iff.mp hp.fix, hp.gaugeFixed_fredholm.of_compact_sub (h.symm.aug _)⟩

theorem AgreeModuloCompact.isFredholm_iff (h : P.AgreeModuloCompact Q) :
    P.IsFredholm ↔ Q.IsFredholm :=
  ⟨h.fredholm, h.symm.fredholm⟩

theorem AgreeModuloCompact.index_eq (h : P.AgreeModuloCompact Q) (hp : P.IsFredholm) :
    P.index = Q.index := by
  rw [← (h.fredholm hp).index_augment (h.admissible_iff.mp hp.fix)]
  exact (hp.gaugeFixed_fredholm.index_eq_of_compact_sub (h.symm.aug _)).symm

theorem AgreeModuloCompact.isFredholm_segment (h : P.AgreeModuloCompact Q) (hp : P.IsFredholm)
    (t : ℝ) : (P.segment Q t).IsFredholm :=
  (h.seg t).fredholm hp

end

theorem Free.isQuasi_shear (h : P.Free) (hB : P.IsLeftInverse B) (hC : P.IsLeftInverse C) :
    (P.augment B).IsQuasiIso (P.augment C) (P.shear B C) Id :=
  IsQuasiIso.of_bijective (hB.bijective_shear hC) Function.bijective_id (h.augment_shear hC B)

/-! ### Change of coordinates -/

namespace Iso

variable {G' X' Y' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {P' : OperatorPair G' X' Y'}
    {x : X ≃L[ℝ] X'} {y : Y ≃L[ℝ] Y'} {g : G ≃L[ℝ] G'}
    {B' : X' →L[ℝ] G'}

theorem isQuasi_augment (h : P.Iso P' x y g) (e : ∀ v, B' (x v) = g (B v)) :
    (P.augment B).IsQuasiIso (P'.augment B') x (y.toContinuousLinearMap.prodMap g) :=
  IsQuasiIso.of_equiv x (y.prodCongr g) (fun v => Prod.ext (h.eqn v) (e v))

private theorem exists_row (B : X →L[ℝ] G) (x : X ≃L[ℝ] X') (g : G ≃L[ℝ] G') :
    ∃ B' : X' →L[ℝ] G', ∀ v, B' (x v) = g (B v) :=
  ⟨g.toContinuousLinearMap.comp (B.comp x.symm.toContinuousLinearMap), fun v =>
    congrArg g (congrArg B (x.symm_apply_apply v))⟩

theorem fredholm (h : P.Iso P' x y g) (hp : P.IsFredholm) : P'.IsFredholm := by
  obtain ⟨B,hB,hf⟩ := hp.exists_fredholm_augmentation
  obtain ⟨B',e⟩ := exists_row B x g
  exact ⟨h.compact hp.compact, B', h.adm hB e, (h.isQuasi_augment e).isFredholm_iff.mp hf⟩

theorem isFredholm_iff (h : P.Iso P' x y g) : P.IsFredholm ↔ P'.IsFredholm :=
  ⟨h.fredholm, h.symm.fredholm⟩

theorem free (h : P.Iso P' x y g) (hp : P.Free) : P'.Free := by
  refine ⟨h.fredholm hp.fredholm, fun a => ?_, h.inj hp.gauge_injective⟩
  obtain ⟨a,rfl⟩ := g.surjective a
  rw [h.gauge, h.eqn, hp.is_complex, map_zero]

theorem free_iff (h : P.Iso P' x y g) : P.Free ↔ P'.Free :=
  ⟨h.free, h.symm.free⟩

variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace G'] [CompleteSpace X'] [CompleteSpace Y']

theorem index_eq (h : P.Iso P' x y g) (hp : P.IsFredholm) : P.index = P'.index := by
  obtain ⟨B',e⟩ := exists_row P.gaugeFixing x g
  exact (hp.index_augment hp.fix).symm.trans
    ((h.isQuasi_augment e).index_eq.trans ((h.fredholm hp).index_augment (h.adm hp.fix e)))

end Iso

/-! ### More general gauge rows

If V L is Fredholm (not necessarily an identity modulo compacts), we can
still test goodness and compute the index using V as gauge-fixing row.
-/

variable {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {V : X →L[ℝ] Z}

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem normalize (h : (V.comp P.L).IsFredholm) :
    ∃ B, P.Admissible B ∧ ∃ U : Y × Z →L[ℝ] Y × G, U.IsFredholm ∧
      U.index = - (V.comp P.L).index ∧ U.comp (P.D.prod V) = P.augment B := by
  obtain ⟨R,_,k⟩ := h.compact_parametrix
  have hf : R.IsFredholm := h.comp_right_iff.mp (isFredholm_id.of_compact_sub k)
  refine ⟨R.comp V, k, (Id).prodMap R, isFredholm_id.prodMap hf, ?_, ?_⟩
  · rw [isFredholm_id.index_prodMap hf, index_id, zero_add,
      eq_neg_iff_add_eq_zero, ← hf.index_comp h,
      isFredholm_id.index_eq_of_compact_sub k, index_id]
  · ext <;> rfl

omit [CompleteSpace X] [CompleteSpace Y] in
theorem isFredholm_of_row (hc : IsCompactOperator (P.D.comp P.L)) (h : (V.comp P.L).IsFredholm)
    (hf : (P.D.prod V).IsFredholm) : P.IsFredholm := by
  obtain ⟨B,hB,U,hU,_,e⟩ := normalize h
  exact ⟨hc, B, hB, e ▸ hU.comp hf⟩

theorem IsFredholm.row (hp : P.IsFredholm) (h : (V.comp P.L).IsFredholm) :
    (P.D.prod V).IsFredholm := by
  obtain ⟨B,hB,U,hU,_,e⟩ := normalize h
  exact hU.comp_left_iff.mp (e.symm ▸ hp.augmentation_fredholm hB)

theorem isFredholm_iff_of_row (hc : IsCompactOperator (P.D.comp P.L)) (h : (V.comp P.L).IsFredholm) :
    P.IsFredholm ↔ (P.D.prod V).IsFredholm :=
  ⟨fun hp => hp.row h, isFredholm_of_row hc h⟩

theorem IsFredholm.index_of_row (hp : P.IsFredholm) (h : (V.comp P.L).IsFredholm) :
    P.index = (P.D.prod V).index - (V.comp P.L).index := by
  obtain ⟨B,hB,U,hU,i,e⟩ := normalize h
  rw [← hp.index_augment hB, ← e, hU.index_comp (hp.row h), i, add_comm, sub_eq_add_neg]

end OperatorPair
end Yamabe.Gauge

end

end

end OAI
