module

public import OAI.Yamabe.Gauge.PairOrientation
public import OAI.Yamabe.Gauge.PairIndex
public import OAI.Yamabe.Fredholm.ContractibleBase
import OAI.Yamabe.Fredholm.DeterminantTransport
import OAI.Yamabe.Fredholm.ColumnStabilization

namespace OAI

public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

open Yamabe.Fredholm unitInterval
open Function (Surjective)
local notation "Id" => ContinuousLinearMap.id ℝ _

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : OperatorPair G X Y} {B C : X →L[ℝ] G}
    {T : Type*} {l : Filter T} {Ps : T → OperatorPair G X Y}
    {os : ∀ i, (Ps i).Orientation} {o : P.Orientation}

theorem PairOrientationLimit.isFredholm_operator (ho : PairOrientationLimit l Ps os P o) : P.IsFredholm :=
    ho.admissible

theorem PairOrientationLimit.eventually_isFredholm (ho : PairOrientationLimit l Ps os P o) : ∀ᶠ i in l,
    (Ps i).IsFredholm :=
  ho.eventually_admissible

namespace OperatorPair

theorem mix_augment (P : OperatorPair G X Y) (B C : X →L[ℝ] G) (t : I) :
    segmentAt (P.augment B) (P.augment C) t = P.augment (segmentAt B C t) := by
  ext v
  · change (1 - (t : ℝ)) • P.D v + (t : ℝ) • P.D v = P.D v
    rw [← add_smul, sub_add_cancel, one_smul]
  · rfl

theorem crossSign_apply (P : OperatorPair G X Y) (o : P.Orientation) :
    P.crossSign o = P.viaRow P.leftInverse o /ₛ DetOrientation.plus _ := by
  rw [crossSign, SignEquiv.trans_apply, SignEquiv.pair_apply, smul_eq_mul, mul_one]

end OperatorPair

variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]

theorem PairOrientationLimit.main (ho : PairOrientationLimit l Ps os P o) :
    DeterminantLimit l (fun i => (Ps i).gaugeFixed) os P.gaugeFixed o :=
  ⟨ho.isFredholm_operator.gaugeFixed_fredholm, ho.eventually_isFredholm.mono fun _ h => h.gaugeFixed_fredholm,
    ho.isFredholm_operator.continuousAt_gaugeFixed.tendsto.comp ho.tends, ho.agrees⟩

theorem pairOrientationLimit_iff (hp : Tendsto Ps l (𝓝 P)) (hg : P.IsFredholm)
    (he : ∀ᶠ i in l, (Ps i).IsFredholm) :
    PairOrientationLimit l Ps os P o ↔ DeterminantLimit l (fun i => (Ps i).gaugeFixed) os P.gaugeFixed o :=
  ⟨PairOrientationLimit.main, fun h => ⟨hg, he, hp, h.agrees⟩⟩

/-! ### The orientation covering of the good locus -/

theorem OperatorPair.coherent : (orientationBundle (G := G) (X := X) (Y := Y)).Coherent where
  identify_smul _ _ s o := doriCoherent.identify_smul _ _ s o
  refl h o := doriCoherent.refl (OperatorPair.IsFredholm.gaugeFixed_fredholm h) o
  local_trans := by
    intro P hp
    change P.IsFredholm at hp
    filter_upwards [hp.continuousAt_gaugeFixed.tendsto.eventually (doriCoherent.local_trans hp.gaugeFixed_fredholm)]
      with Q h hq
    change Q.IsFredholm at hq
    filter_upwards [hq.continuousAt_gaugeFixed.tendsto.eventually (h hq.gaugeFixed_fredholm)]
      with R k hr using k (OperatorPair.IsFredholm.gaugeFixed_fredholm hr)

theorem pairOrientationLimit_const (hp : P.IsFredholm) (l : Filter T) (o : P.Orientation) :
    PairOrientationLimit l (fun _ => P) (fun _ => o) P o :=
  OperatorPair.coherent.const hp l o

theorem PairOrientationLimit.scale (ho : PairOrientationLimit l Ps os P o) (s : ℤˣ) :
    PairOrientationLimit l Ps (fun i => s • os i) P (s • o) :=
  ho.smul OperatorPair.coherent s

theorem OperatorPair.exists_orientation [TopologicalSpace T] [ContractibleSpace T]
    (hc : Continuous Ps) (h : ∀ t, (Ps t).IsFredholm) :
    ∃ us, ∀ t, PairOrientationLimit (𝓝 t) Ps us (Ps t) (us t) :=
  coherent.exists_cont hc h

/-- A continuous local orientation (relative to the good locus). -/
theorem OperatorPair.IsFredholm.local_section (hp : P.IsFredholm) (o : P.Orientation) :
    ∃ s : ∀ Q : OperatorPair G X Y, Q.Orientation, s P = o ∧
      ∀ᶠ Q in 𝓝 P, Q.IsFredholm → PairOrientationLimit (𝓝[{R | R.IsFredholm}] Q) id s Q (s Q) := by
  refine ⟨fun Q => (orientationBundle.identify P Q).symm o, ?_, ?_⟩
  · exact (Equiv.symm_apply_eq _).mpr (coherent.refl hp o).symm
  filter_upwards [coherent.eventually_chart hp] with Q h hq
  exact (h hq).lim hq self_mem_nhdsWithin (tendsto_id.mono_left nhdsWithin_le_nhds)
    (.of_forall fun R => ((orientationBundle.identify P R).apply_symm_apply _).trans
      ((orientationBundle.identify P Q).apply_symm_apply _).symm)

/-! ### Comparison isomorphisms -/

namespace OperatorPair

theorem IsFredholm.viaRow_gaugeFixing (hp : P.IsFredholm) (o : P.Orientation) :
    P.viaRow P.gaugeFixing o = o :=
  doriCoherent.segmentTransport_self hp.gaugeFixed_fredholm o

/-- Comparison via different gauge-fixing rows amounts to transport
along the straight line between the two augmentations. -/
theorem IsFredholm.viaRow_eq (hp : P.IsFredholm) (hB : P.Admissible B) (hC : P.Admissible C)
    (o : P.Orientation) :
    DetOrientation.segmentTransport _ _ (P.viaRow B o) = P.viaRow C o :=
  doriCoherent.segmentTransport_triangle (P.augment P.gaugeFixing) (P.augment B) (P.augment C)
    (fun t u => by rw [mix_augment, mix_augment]; exact hp.augmentation_fredholm (hp.fix.mix (hB.mix hC t) u)) o

end OperatorPair

variable {Bs : T → X →L[ℝ] G}

theorem PairOrientationLimit.via (ho : PairOrientationLimit l Ps os P o)
    (hb : Tendsto Bs l (𝓝 B)) (hB : P.Admissible B)
    (hBs : ∀ᶠ i in l, (Ps i).Admissible (Bs i)) :
    DeterminantLimit l (fun i => (Ps i).augment (Bs i)) (fun i => (Ps i).viaRow (Bs i) (os i))
      (P.augment B) (P.viaRow B o) := by
  refine doriCoherent.lim_segmentTransport ho.main (OperatorPair.tendsto_augment ho.tends hb) ?_ ?_
  · intro t
    rw [OperatorPair.gaugeFixed, OperatorPair.mix_augment]
    exact ho.isFredholm_operator.augmentation_fredholm (ho.isFredholm_operator.fix.mix hB t)
  filter_upwards [ho.eventually_isFredholm, hBs] with i hg h t
  rw [OperatorPair.gaugeFixed, OperatorPair.mix_augment]
  exact hg.augmentation_fredholm (hg.fix.mix h t)

/-- Convergence equivalently via any family of admissible rows. -/
theorem pairOrientationLimit_iff_determinantLimit_via (hp : Tendsto Ps l (𝓝 P)) (hg : P.IsFredholm)
    (he : ∀ᶠ i in l, (Ps i).IsFredholm) (hb : Tendsto Bs l (𝓝 B))
    (hB : P.Admissible B) (hBs : ∀ᶠ i in l, (Ps i).Admissible (Bs i)) :
    PairOrientationLimit l Ps os P o ↔
      DeterminantLimit l (fun i => (Ps i).augment (Bs i)) (fun i => (Ps i).viaRow (Bs i) (os i))
        (P.augment B) (P.viaRow B o) :=
  SignBundle.lim_map_iff hg he hp (fun i => (Ps i).viaRow (Bs i))
    (fun _ hu => PairOrientationLimit.via hu hb hB hBs)

theorem pairOrientationLimit_via_symm (hp : Tendsto Ps l (𝓝 P)) (hg : P.IsFredholm)
    (he : ∀ᶠ i in l, (Ps i).IsFredholm) (hb : Tendsto Bs l (𝓝 B))
    (hB : P.Admissible B) (hBs : ∀ᶠ i in l, (Ps i).Admissible (Bs i))
    {us : ∀ i, DetOrientation ((Ps i).augment (Bs i))} {u : DetOrientation (P.augment B)}
    (hu : DeterminantLimit l (fun i => (Ps i).augment (Bs i)) us (P.augment B) u) :
    PairOrientationLimit l Ps (fun i => ((Ps i).viaRow (Bs i)).symm (us i)) P ((P.viaRow B).symm u) := by
  rw [pairOrientationLimit_iff_determinantLimit_via hp hg he hb hB hBs]
  simpa only [SignEquiv.apply_symm_apply]

theorem OperatorPair.IsFredholm.viaRow_cont [TopologicalSpace T] (hp : P.IsFredholm)
    (hb : Continuous Bs) (hBs : ∀ t, P.Admissible (Bs t)) (o : P.Orientation) :
    determinantBundle.ContinuousSection (fun t => P.augment (Bs t)) (fun t => P.viaRow (Bs t) o) :=
  fun t => (pairOrientationLimit_const hp (𝓝 t) o).via (hb.tendsto t) (hBs t) (.of_forall hBs)

theorem PairOrientationLimit.via_lift (ho : PairOrientationLimit l Ps os P o) (hp : P.Free) :
    DeterminantLimit l (fun i => (Ps i).augment (Ps i).leftInverse) (fun i => (Ps i).viaRow (Ps i).leftInverse (os i))
      (P.augment P.leftInverse) (P.viaRow P.leftInverse o) :=
  ho.via (hp.continuousAt_lift.tendsto.comp ho.tends) hp.lift.adm
    ((ho.tends.eventually (OperatorPair.lift_spec ⟨_, hp.lift⟩).1).mono fun _ h => h.adm)

namespace OperatorPair

/-! ### Independence of exact gauge-fixing on the free locus -/

/-- Two left inverses compute the same determinant orientation,
where we identify augmentations via the change-of-slice shear. -/
theorem Free.viaRow_left (hp : P.Free) (hB : P.IsLeftInverse B) (hC : P.IsLeftInverse C)
    (o : P.Orientation) :
    DetOrientation.map _ _ (P.shear B C) Id (P.viaRow B o) = P.viaRow C o := by
  -- Deform C to B: via and map are both continuous.
  let V := segmentAt B C
  have cv : Continuous V := mixI_continuous ..
  have hv (t) : P.IsLeftInverse (V t) := hB.mix hC t
  have ha := hp.fredholm.viaRow_cont cv (fun t => (hv t).adm) o
  have hb : determinantBundle.ContinuousSection (fun t => P.augment (V t)) (fun t =>
      DetOrientation.map _ _ (P.shear B (V t)) Id (P.viaRow B o)) := by
    have cs : Continuous (fun t => P.shear B (V t)) :=
      continuous_const.add ((continuous_const.sub cv).const_clm_comp P.L)
    have q t := hp.isQuasi_shear hB (hv t)
    intro t
    exact DeterminantLimit.map (doriCoherent.const (hp.fredholm.augmentation_fredholm hB.adm) _ (P.viaRow B o))
      (ha t).tends (cs.tendsto t) tendsto_const_nhds (q t) (.of_forall q)
  have vz : V 0 = B := mixI_zero ..
  have vo : V 1 = C := mixI_one ..
  rw [← vo]
  exact congrFun (hb.eq ha (i := 0) (by rw [vz, shear_self, DetOrientation.map_refl])) 1

theorem Free.crossSign_eq (hp : P.Free) (hi : P.index = 0) (hs : Surjective P.D)
    (hB : P.IsLeftInverse B) (o : P.Orientation) :
    P.crossSign o = P.viaRow B o /ₛ DetOrientation.plus _ := by
  rw [crossSign_apply,
    ← (DetOrientation.map (P.augment P.leftInverse) (P.augment B) (P.shear P.leftInverse B) Id).sdiv_apply,
    hp.viaRow_left hp.lift hB, DetOrientation.map_plus (hp.bijective_augment hp.lift hi hs)]

end OperatorPair

theorem PairOrientationLimit.crossSign (ho : PairOrientationLimit l Ps os P o) (hp : P.Free)
    (hi : P.index = 0)
    (hs : Surjective P.D) :
    ∀ᶠ i in l, (Ps i).crossSign (os i) = P.crossSign o := by
  simp only [OperatorPair.crossSign_apply]
  have h := ho.via_lift hp
  exact h.ratio (DeterminantLimit.plus (hp.bijective_augment hp.lift hi hs) h.tends) doriCoherent

end Yamabe.Gauge

end

end

end OAI
