module

public import OAI.Yamabe.Gauge.OrientationCover
import OAI.Yamabe.Fredholm.DeterminantTransport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.Yamabe.Fredholm.ColumnStabilization

namespace OAI

public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

open Yamabe.Fredholm unitInterval
open Function (Surjective)

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P Q : OperatorPair G X Y} {B : X →L[ℝ] G}
    {T : Type*} {l : Filter T} {Ps : T → OperatorPair G X Y}
    {os : ∀ i, (Ps i).Orientation} {o : P.Orientation}

variable {G' X' Y' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {P' : OperatorPair G' X' Y'}
    {x : X ≃L[ℝ] X'} {y : Y ≃L[ℝ] Y'} {g : G ≃L[ℝ] G'}
    {B' : X' →L[ℝ] G'}
    {xs : T → X ≃L[ℝ] X'} {ys : T → Y ≃L[ℝ] Y'} {gs : T → G ≃L[ℝ] G'}

namespace OperatorPair

/-! ### Conjugation -/

theorem push_apply (x : X ≃L[ℝ] X') (g : G ≃L[ℝ] G') (B : X →L[ℝ] G) (v : X') :
    push x g B v = g (B (x.symm v)) := rfl

@[simp]
theorem push_apply_apply (x : X ≃L[ℝ] X') (g : G ≃L[ℝ] G') (B : X →L[ℝ] G) (v : X) :
    push x g B (x v) = g (B v) := by rw [push_apply, x.symm_apply_apply]

theorem eq_push (e : ∀ v, B' (x v) = g (B v)) : B' = push x g B := by
  ext v
  obtain ⟨v, rfl⟩ := x.surjective v
  rw [e, push_apply_apply]

theorem Iso.admissible_push (h : P.Iso P' x y g) (hB : P.Admissible B) : P'.Admissible (push x g B) :=
  h.adm hB (push_apply_apply _ _ _)

theorem Iso.left_push (h : P.Iso P' x y g) (hB : P.IsLeftInverse B) : P'.IsLeftInverse (push x g B) :=
  h.left hB (push_apply_apply _ _ _)

theorem iso_conj (P : OperatorPair G X Y) (x : X ≃L[ℝ] X') (y : Y ≃L[ℝ] Y') (g : G ≃L[ℝ] G') :
    P.Iso (P.conj x y g) x y g :=
  ⟨push_apply_apply _ _ _, push_apply_apply _ _ _⟩

theorem Iso.eq_conj (h : P.Iso P' x y g) : P' = P.conj x y g :=
  OperatorPair.ext (eq_push h.gauge) (eq_push h.eqn)

@[simp] theorem conj_refl (P : OperatorPair G X Y) :
    P.conj (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) = P := rfl

@[simp] theorem conj_symm (P : OperatorPair G X Y) (x : X ≃L[ℝ] X') (y : Y ≃L[ℝ] Y') (g : G ≃L[ℝ] G') :
    (P.conj x y g).conj x.symm y.symm g.symm = P :=
  (P.iso_conj x y g).symm.eq_conj.symm

theorem AgreeModuloCompact.conj (h : P.AgreeModuloCompact Q) (x : X ≃L[ℝ] X') (y : Y ≃L[ℝ] Y')
    (g : G ≃L[ℝ] G') :
    (P.conj x y g).AgreeModuloCompact (Q.conj x y g) :=
  (P.iso_conj ..).near (Q.iso_conj ..) h

theorem tendsto_cle_symm [CompleteSpace X]
    (hx : Tendsto (fun i => (xs i).toContinuousLinearMap) l (𝓝 x.toContinuousLinearMap)) :
    Tendsto (fun i => (xs i).symm.toContinuousLinearMap) l (𝓝 x.symm.toContinuousLinearMap) := by
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
    (contDiffAt_map_inverse (n := 0) x).continuousAt.tendsto.comp hx

theorem tendsto_push [CompleteSpace X]
    (hx : Tendsto (fun i => (xs i).toContinuousLinearMap) l (𝓝 x.toContinuousLinearMap))
    (hg : Tendsto (fun i => (gs i).toContinuousLinearMap) l (𝓝 g.toContinuousLinearMap))
    {Bs : T → X →L[ℝ] G} (hb : Tendsto Bs l (𝓝 B)) :
    Tendsto (fun i => push (xs i) (gs i) (Bs i)) l (𝓝 (push x g B)) :=
  hg.clmCompBlock (hb.clmCompBlock (tendsto_cle_symm hx))

theorem tendsto_conj [CompleteSpace G] [CompleteSpace X]
    (hp : Tendsto Ps l (𝓝 P))
    (hx : Tendsto (fun i => (xs i).toContinuousLinearMap) l (𝓝 x.toContinuousLinearMap))
    (hy : Tendsto (fun i => (ys i).toContinuousLinearMap) l (𝓝 y.toContinuousLinearMap))
    (hg : Tendsto (fun i => (gs i).toContinuousLinearMap) l (𝓝 g.toContinuousLinearMap)) :
    Tendsto (fun i => (Ps i).conj (xs i) (ys i) (gs i)) l (𝓝 (P.conj x y g)) :=
  tendsto_iff.mpr ⟨tendsto_push hg hx (tendsto_iff.mp hp).1,
    tendsto_push hx hy (tendsto_iff.mp hp).2⟩

end OperatorPair

variable {G'' X'' Y'' : Type*}
    [NormedAddCommGroup G''] [NormedSpace ℝ G'']
    [NormedAddCommGroup X''] [NormedSpace ℝ X'']
    [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']
    {x' : X' ≃L[ℝ] X''} {y' : Y' ≃L[ℝ] Y''} {g' : G' ≃L[ℝ] G''}
    {P'' : OperatorPair G'' X'' Y''}

namespace OperatorPair

theorem conj_trans (P : OperatorPair G X Y)
    (x : X ≃L[ℝ] X') (y : Y ≃L[ℝ] Y') (g : G ≃L[ℝ] G')
    (x' : X' ≃L[ℝ] X'') (y' : Y' ≃L[ℝ] Y'') (g' : G' ≃L[ℝ] G'') :
    P.conj (x.trans x') (y.trans y') (g.trans g') = (P.conj x y g).conj x' y' g' :=
  rfl

end OperatorPair

variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace G'] [CompleteSpace X'] [CompleteSpace Y']

namespace OperatorPair

/-! ### Naturality of comparison -/

/-- Computes the transport `isoTransport` of orientations under change of
coordinates, via any admissible row that transforms along. -/
theorem Iso.isoTransport_viaRow (h : P.Iso P' x y g) (hp : P.IsFredholm)
    (hB : P.Admissible B) (e : ∀ v, B' (x v) = g (B v)) (o : P.Orientation) :
    P'.viaRow B' (P.isoTransport P' x y g o) =
      DetOrientation.map _ _ x (y.toContinuousLinearMap.prodMap g) (P.viaRow B o) := by
  rw [eq_push e]
  -- Deform B to the standard row. Both sides are continuous sections.
  let V := segmentAt P.gaugeFixing B
  have cv : Continuous V := mixI_continuous ..
  have cw : Continuous (fun t => push x g (V t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      tendsto_push tendsto_const_nhds tendsto_const_nhds (cv.tendsto t)
  have hv t : P.Admissible (V t) := hp.fix.mix hB t
  have ha := (h.fredholm hp).viaRow_cont cw (fun t => h.admissible_push (hv t)) (P.isoTransport P' x y g o)
  have q t := h.isQuasi_augment (push_apply_apply x g (V t))
  have hb : determinantBundle.ContinuousSection (fun t => P'.augment (push x g (V t))) (fun t =>
      DetOrientation.map _ _ x (y.toContinuousLinearMap.prodMap g) (P.viaRow (V t) o)) :=
    fun t => DeterminantLimit.map (hp.viaRow_cont cv hv o t) (ha t).tends
      tendsto_const_nhds tendsto_const_nhds (q t) (.of_forall q)
  have vz : V 0 = P.gaugeFixing := mixI_zero ..
  have vo : V 1 = B := mixI_one ..
  rw [← vo]
  refine congrFun (ha.eq hb (i := 0) ?_) 1
  rw [vz, hp.viaRow_gaugeFixing, isoTransport]
  exact SignEquiv.apply_symm_apply _ _

theorem IsFredholm.isoTransport_refl (hp : P.IsFredholm) (o : P.Orientation) :
    P.isoTransport P (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) o = o := by
  apply (P.viaRow P.gaugeFixing).injective
  exact ((Iso.refl P).isoTransport_viaRow hp hp.fix (fun _ => rfl) o).trans (DetOrientation.map_refl _ _)

theorem Iso.crossSign_isoTransport (h : P.Iso P' x y g) (hp : P.Free)
    (hi : P.index = 0) (hs : Surjective P.D) (o : P.Orientation) :
    P'.crossSign (P.isoTransport P' x y g o) = P.crossSign o := by
  rw [(h.free hp).crossSign_eq ((h.index_eq hp.fredholm).symm.trans hi) (h.surjective hs)
    (h.left_push hp.lift), h.isoTransport_viaRow hp.fredholm hp.lift.adm (push_apply_apply _ _ _),
    OperatorPair.crossSign_apply,
    ← DetOrientation.map_plus (hp.bijective_augment hp.lift hi hs)]
  exact SignEquiv.sdiv_apply _ _ _

theorem Iso.isoTransport_trans [CompleteSpace G''] [CompleteSpace X''] [CompleteSpace Y'']
    (h : P.Iso P' x y g) (h' : P'.Iso P'' x' y' g') (hp : P.IsFredholm) (o : P.Orientation) :
    P.isoTransport P'' (x.trans x') (y.trans y') (g.trans g') o =
      P'.isoTransport P'' x' y' g' (P.isoTransport P' x y g o) := by
  let U := push x g P.gaugeFixing
  let V := push x' g' U
  have e : ∀ v, U (x v) = g (P.gaugeFixing v) := push_apply_apply x g P.gaugeFixing
  have f : ∀ v, V (x' v) = g' (U v) := push_apply_apply x' g' U
  have d (v) : V ((x.trans x') v) = (g.trans g') (P.gaugeFixing v) :=
    (f (x v)).trans (congrArg g' (e v))
  apply (P''.viaRow V).injective
  rw [(h.trans h').isoTransport_viaRow hp hp.fix d,
    h'.isoTransport_viaRow (h.fredholm hp) (h.admissible_push hp.fix) f,
    h.isoTransport_viaRow hp hp.fix e]
  exact DetOrientation.map_comp (h.isQuasi_augment e) (h'.isQuasi_augment f) _

theorem Iso.isoTransport_symm (h : P.Iso P' x y g) (hp : P.IsFredholm) :
    P'.isoTransport P x.symm y.symm g.symm = (P.isoTransport P' x y g).symm := by
  ext o'
  rw [SignEquiv.eq_symm_apply, ← h.symm.isoTransport_trans h (h.fredholm hp)]
  simpa using (h.fredholm hp).isoTransport_refl o'

end OperatorPair

open OperatorPair

theorem PairOrientationLimit.imap (ho : PairOrientationLimit l Ps os P o) (h : P.Iso P' x y g)
    {Ps' : T → OperatorPair G' X' Y'}
    (he : ∀ᶠ i in l, (Ps i).Iso (Ps' i) (xs i) (ys i) (gs i))
    (hx : Tendsto (fun i => (xs i).toContinuousLinearMap) l (𝓝 x.toContinuousLinearMap))
    (hy : Tendsto (fun i => (ys i).toContinuousLinearMap) l (𝓝 y.toContinuousLinearMap))
    (hg : Tendsto (fun i => (gs i).toContinuousLinearMap) l (𝓝 g.toContinuousLinearMap)) :
    PairOrientationLimit l Ps' (fun i => (Ps i).isoTransport (Ps' i) (xs i) (ys i) (gs i) (os i))
      P' (P.isoTransport P' x y g o) := by
  have ht : Tendsto Ps' l (𝓝 P') := by
    rw [h.eq_conj]
    exact (tendsto_conj ho.tends hx hy hg).congr' (he.mono fun _ k => k.eq_conj.symm)
  have hp := ho.isFredholm_operator
  have hk := he.and ho.eventually_isFredholm
  have hb := tendsto_push hx hg (hp.continuousAt_gaugeFixing.tendsto.comp ho.tends)
  unfold OperatorPair.isoTransport
  exact pairOrientationLimit_via_symm ht (h.fredholm hp) (hk.mono fun _ k => k.1.fredholm k.2)
    hb (h.admissible_push hp.fix) (hk.mono fun _ k => k.1.admissible_push k.2.fix)
    (DeterminantLimit.map ho.main (tendsto_augment ht hb) hx (tendsto_prodMapL hy hg)
      (h.isQuasi_augment (push_apply_apply _ _ _))
      (he.mono fun _ k => k.isQuasi_augment (push_apply_apply _ _ _)))

end Yamabe.Gauge

end

end

end OAI
