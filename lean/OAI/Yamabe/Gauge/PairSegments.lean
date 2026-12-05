module

public import OAI.Yamabe.Gauge.Conjugation
import OAI.Yamabe.Fredholm.ColumnStabilization

namespace OAI

public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

open Yamabe.Fredholm unitInterval

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P Q : OperatorPair G X Y} {B C : X →L[ℝ] G}
    {T : Type*} {l : Filter T} {Ps : T → OperatorPair G X Y}
    {os : ∀ i, (Ps i).Orientation} {o : P.Orientation}

namespace OperatorPair

/-! ### Segments of good pairs

The additive structure on pairs (and topology) is inherited from
the product of operator spaces. `P.seg Q t` and `segmentAt P Q t` are
interchangeable on the unit interval.
-/

theorem mixI_eq (P Q : OperatorPair G X Y) (t : I) : segmentAt P Q t = P.segment Q t := rfl

instance : IsTopologicalAddGroup (OperatorPair G X Y) where
  continuous_add := isEmbedding.continuous_iff.mpr
    ((isEmbedding.continuous.comp continuous_fst).add
      (isEmbedding.continuous.comp continuous_snd))
  continuous_neg := isEmbedding.continuous_iff.mpr isEmbedding.continuous.neg

instance : ContinuousSMul ℝ (OperatorPair G X Y) where
  continuous_smul := isEmbedding.continuous_iff.mpr
    (continuous_fst.smul (isEmbedding.continuous.comp continuous_snd))

theorem isFredholm_segment_start (h : ∀ t : I, (P.segment Q t).IsFredholm) :
    P.IsFredholm := by simpa using h 0

theorem isFredholm_segment_end (h : ∀ t : I, (P.segment Q t).IsFredholm) :
    Q.IsFredholm := by simpa using h 1

theorem isFredholm_segment_rev (h : ∀ t : I, (P.segment Q t).IsFredholm) (t : I) :
    (Q.segment P t).IsFredholm := by
  simpa [segment, add_comm] using h (σ t)

theorem augment_segment (P Q : OperatorPair G X Y) (B C : X →L[ℝ] G) (t : I) :
    (P.segment Q t).augment (segmentAt B C t) = segmentAt (P.augment B) (Q.augment C) t := by
  ext <;> rfl

theorem Admissible.seg (hB : P.Admissible B) (hC : Q.Admissible C) (k : IsCompactOperator (P.L - Q.L))
    (t : I) : (P.segment Q t).Admissible (segmentAt B C t) := by
  have hk : IsCompactOperator (Q.L - P.L) := by rw [← neg_sub]; exact k.neg
  exact (hB.mix (hC.of_compact hk) t).of_compact (segment_gauge k t)

@[simp] theorem segmentTransport_self (P : OperatorPair G X Y) (o : P.Orientation) : P.segmentTransport P o = o := by
  rw [segmentTransport, dite_eq_left rfl]
  rfl

theorem segmentTransport_eq_cast (e : P = Q) : P.segmentTransport Q = signCast Orientation e := by
  rw [segmentTransport, dite_eq_left e]

end OperatorPair

variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]

namespace OperatorPair

theorem isFredholm_segment_index (h : ∀ t : I, (P.segment Q t).IsFredholm) : P.index = Q.index := by
  simpa only [mixI_zero, mixI_one] using index_constant (mixI_continuous P Q) h 0 1

private theorem tube {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace T] {f : T × K → OperatorPair G X Y} {x : T}
    (hc : Continuous f) (h : ∀ t, (f (x, t)).IsFredholm) :
    ∀ᶠ y in 𝓝 x, ∀ t,
      IsCompactOperator ((f (y, t)).D.comp (f (y, t)).L) → (f (y, t)).IsFredholm := by
  suffices ∀ᶠ y in 𝓝 x, ∀ t ∈ Set.univ,
      IsCompactOperator ((f (y, t)).D.comp (f (y, t)).L) → (f (y, t)).IsFredholm by simpa
  exact isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
    ((hc.tendsto _).eventually (h t).eventually).mono fun _ hy hk => (hy hk).1

/-- All nearby segments of comparable gauge rows are good too,
provided their endpoints are complexes modulo compacts. -/
theorem eventually_isFredholm_segment (h : ∀ t : I, (P.segment Q t).IsFredholm) :
    ∀ᶠ p in 𝓝 (P, Q),
      IsCompactOperator (p.1.D.comp p.1.L) → IsCompactOperator (p.2.D.comp p.2.L) →
      IsCompactOperator (p.1.L - p.2.L : G →L[ℝ] X) → ∀ t : I, (p.1.segment p.2 t).IsFredholm := by
  have hc : Continuous (fun p : (OperatorPair G X Y × OperatorPair G X Y) × I => p.1.1.segment p.1.2 p.2) :=
    continuous_segment continuous_fst.fst continuous_fst.snd
      (continuous_subtype_val.comp continuous_snd)
  exact (tube (x := (P, Q)) hc h).mono fun _ hp ha hb k t =>
    hp t (segment_compact ha hb k t)

/-- Any two nearby good pairs of common gauge have good segment. -/
theorem IsFredholm.eventually_isFredholm_segment (hp : P.IsFredholm) :
    ∀ᶠ p in 𝓝 (P, P),
      p.1.IsFredholm → p.2.IsFredholm → p.1.L = p.2.L → ∀ t : I, (p.1.segment p.2 t).IsFredholm := by
  have h (t : I) : (P.segment P t).IsFredholm := by simpa
  exact (OperatorPair.eventually_isFredholm_segment h).mono fun p h ha hb e =>
    h ha.compact hb.compact (by rw [e, sub_self]; exact isCompactOperator_zero)

/-- Nearby triangles are good too (same assumptions pairwise). -/
theorem IsFredholm.eventually_isFredholm_triangle (hp : P.IsFredholm) :
    ∀ᶠ p in 𝓝 (P, P, P),
      let a := p.1
      let b := p.2.1
      let c := p.2.2
      IsCompactOperator (a.D.comp a.L) →
      IsCompactOperator (b.D.comp b.L) →
      IsCompactOperator (c.D.comp c.L) →
      IsCompactOperator (a.L - b.L : G →L[ℝ] X) →
      IsCompactOperator (b.L - c.L : G →L[ℝ] X) →
      ∀ t u : I, (a.segment (b.segment c t) u).IsFredholm := by
  have hc : Continuous (fun p : (OperatorPair G X Y × OperatorPair G X Y × OperatorPair G X Y) × (I × I) =>
      p.1.1.segment (p.1.2.1.segment p.1.2.2 p.2.1) p.2.2) :=
    continuous_segment continuous_fst.fst
      (continuous_segment continuous_fst.snd.fst continuous_fst.snd.snd
        (continuous_subtype_val.comp continuous_snd.fst))
      (continuous_subtype_val.comp continuous_snd.snd)
  filter_upwards [tube (x := (P, P, P)) hc (by simpa)] with p h
  intro a b c ha hb hc hab hbc t u
  apply h (t, u)
  refine segment_compact ha (segment_compact hb hc hbc t) ?_ u
  rw [← sub_add_sub_cancel a.L b.L]
  exact hab.add (segment_gauge hbc t)

end OperatorPair

/-! ### Orientation transport -/

namespace OperatorPair

theorem IsFredholm.segmentTransport_eq (hp : P.IsFredholm) (Q : OperatorPair G X Y) :
    P.segmentTransport Q = orientationBundle.segmentTransport P Q := by
  by_cases e : P = Q
  · subst Q
    ext o
    rw [segmentTransport_self]
    exact (coherent.segmentTransport_self hp o).symm
  rw [segmentTransport, dite_eq_right e]

theorem segmentTransport_symm (h : ∀ t : I, (P.segment Q t).IsFredholm) :
    Q.segmentTransport P = (P.segmentTransport Q).symm := by
  rw [(isFredholm_segment_start h).segmentTransport_eq, (isFredholm_segment_end h).segmentTransport_eq]
  exact coherent.segmentTransport_symm h

/-- Cocycle law on a triangle of good pairs. -/
theorem segmentTransport_triangle {R : OperatorPair G X Y}
    (h : ∀ t u : I, (P.segment (Q.segment R t) u).IsFredholm)
    (o : P.Orientation) :
    Q.segmentTransport R (P.segmentTransport Q o) = P.segmentTransport R o := by
  have hp : P.IsFredholm := isFredholm_segment_start (h 0)
  have hq : Q.IsFredholm := by simpa using h 0 1
  rw [hq.segmentTransport_eq, hp.segmentTransport_eq, hp.segmentTransport_eq]
  exact coherent.segmentTransport_triangle P Q R h o

theorem AgreeModuloCompact.segmentTransport_trans {R : OperatorPair G X Y}
    (h : P.AgreeModuloCompact Q) (k : Q.AgreeModuloCompact R) (hp : P.IsFredholm) (o : P.Orientation) :
    Q.segmentTransport R (P.segmentTransport Q o) = P.segmentTransport R o :=
  segmentTransport_triangle (fun t u => (h.trans (k.seg t)).isFredholm_segment hp u) o

theorem AgreeModuloCompact.segmentTransport_symm (h : P.AgreeModuloCompact Q) (hp : P.IsFredholm) :
    Q.segmentTransport P = (P.segmentTransport Q).symm :=
  OperatorPair.segmentTransport_symm fun t => h.isFredholm_segment hp t

end OperatorPair

open OperatorPair

variable {Qs : T → OperatorPair G X Y}

theorem PairOrientationLimit.segmentTransport (ho : PairOrientationLimit l Ps os P o)
    (hq : Tendsto Qs l (𝓝 Q))
    (h : ∀ t : I, (P.segment Q t).IsFredholm)
    (hs : ∀ᶠ i in l, ∀ t : I, ((Ps i).segment (Qs i) t).IsFredholm) :
    PairOrientationLimit l Qs (fun i => (Ps i).segmentTransport (Qs i) (os i)) Q (P.segmentTransport Q o) := by
  rw [ho.isFredholm_operator.segmentTransport_eq]
  refine (coherent.lim_segmentTransport ho hq h hs).congr ?_
  filter_upwards [ho.eventually_isFredholm] with i hi
  rw [hi.segmentTransport_eq]

theorem PairOrientationLimit.segmentTransport_near (ho : PairOrientationLimit l Ps os P o)
    (hq : Tendsto Qs l (𝓝 Q))
    (h : P.AgreeModuloCompact Q) (hs : ∀ᶠ i in l, (Ps i).AgreeModuloCompact (Qs i)) :
    PairOrientationLimit l Qs (fun i => (Ps i).segmentTransport (Qs i) (os i)) Q (P.segmentTransport Q o) :=
  ho.segmentTransport hq (fun t => h.isFredholm_segment ho.isFredholm_operator t)
    ((hs.and ho.eventually_isFredholm).mono fun _ k t => k.1.isFredholm_segment k.2 t)

namespace OperatorPair

/-- Transport along a continuous path is characterized by continuous
extension of the orientation. -/
theorem along_eq {f : I → OperatorPair G X Y} {s : ∀ t, (f t).Orientation}
    (hs : ∀ t, PairOrientationLimit (𝓝 t) f s (f t) (s t)) :
    pathTransport f (s 0) = s 1 :=
  SignBundle.ContinuousSection.along hs coherent

theorem segmentTransport_apply {f : I → OperatorPair G X Y} {s : ∀ t, (f t).Orientation}
    (hs : ∀ t, PairOrientationLimit (𝓝 t) f s (f t) (s t))
    (hf : ∀ t : I, f t = (f 0).segment (f 1) t) :
    (f 0).segmentTransport (f 1) (s 0) = s 1 := by
  rw [(hs 0).isFredholm_operator.segmentTransport_eq]
  exact SignBundle.ContinuousSection.segmentTransport_apply hs coherent hf

/-! ### Compatibility of orientation transport -/

/-- Transport can be computed via augmentation whenever the
interpolated rows are admissible. -/
theorem segmentTransport_viaRow (h : ∀ t : I, (P.segment Q t).IsFredholm)
    (hb : ∀ t : I, (P.segment Q t).Admissible (segmentAt B C t)) (o : P.Orientation) :
    Q.viaRow C (P.segmentTransport Q o) = DetOrientation.segmentTransport _ _ (P.viaRow B o) := by
  have e := coherent.segmentTransport_map doriCoherent
    (f := segmentAt P Q) (g := fun t => (segmentAt P Q t).augment (segmentAt B C t))
    (by simp) (fun t => by
      rw [mixI_zero, mixI_zero, mixI_one, mixI_one]; exact augment_segment P Q B C t)
    h (fun t => (segmentAt P Q t).viaRow (segmentAt B C t))
    (fun s hs t => PairOrientationLimit.via (hs t) ((mixI_continuous B C).tendsto t)
      (hb t) (.of_forall hb))
  rw [mixI_zero, mixI_zero, mixI_one, mixI_one] at e
  rw [(isFredholm_segment_start h).segmentTransport_eq]
  exact (e o).symm

theorem AgreeModuloCompact.segmentTransport_viaRow (h : P.AgreeModuloCompact Q)
    (hp : P.IsFredholm) (hB : P.Admissible B) (hC : Q.Admissible C)
    (o : P.Orientation) :
    Q.viaRow C (P.segmentTransport Q o) = DetOrientation.segmentTransport _ _ (P.viaRow B o) :=
  OperatorPair.segmentTransport_viaRow (fun t => h.isFredholm_segment hp t) (hB.seg hC h.gauge) o

variable {G' X' Y' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {P' : OperatorPair G' X' Y'}
    {x : X ≃L[ℝ] X'} {y : Y ≃L[ℝ] Y'} {g : G ≃L[ℝ] G'}
    {Q' : OperatorPair G' X' Y'}
    [CompleteSpace G'] [CompleteSpace X'] [CompleteSpace Y']

/-- Naturality under change of coordinates. -/
theorem Iso.isoTransport_segmentTransport (hp : P.Iso P' x y g) (hq : Q.Iso Q' x y g)
    (h : ∀ t : I, (P.segment Q t).IsFredholm) (o : P.Orientation) :
    Q.isoTransport Q' x y g (P.segmentTransport Q o) = P'.segmentTransport Q' (P.isoTransport P' x y g o) := by
  have e := coherent.segmentTransport_map coherent (f := segmentAt P Q) (g := segmentAt P' Q')
    (by simp) (by simp) h
    (fun t => (segmentAt P Q t).isoTransport (segmentAt P' Q' t) x y g)
    (fun s hs t => PairOrientationLimit.imap (hs t) (hp.seg hq t) (.of_forall fun u => hp.seg hq u)
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds)
  rw [mixI_zero, mixI_zero, mixI_one, mixI_one] at e
  rw [(isFredholm_segment_start h).segmentTransport_eq, (hp.fredholm (isFredholm_segment_start h)).segmentTransport_eq]
  exact (e o).symm

end OperatorPair
end Yamabe.Gauge

end

end

end OAI
