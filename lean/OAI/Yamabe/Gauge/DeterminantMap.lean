module

public import OAI.Yamabe.Gauge.PairQuasiIsomorphism
import OAI.Yamabe.Gauge.Conjugation
import OAI.Yamabe.Fredholm.ColumnStabilization
import OAI.Yamabe.Fredholm.DeterminantTransport

namespace OAI

/-!
# Auxiliary quasi-map lemmas
-/

set_option autoImplicit false

public noncomputable section

open Function Filter
open scoped Topology

namespace Yamabe.Gauge.OperatorPair

section openness

open ContinuousLinearMap

variable {X Y X' Y' V W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {L : X →L[ℝ] Y} {L' : X' →L[ℝ] Y'}
  {p : X →L[ℝ] X'} {q : Y →L[ℝ] Y'}

private theorem from_borders (comm : ∀ x, L' (p x) = q (L x))
    (C : V →L[ℝ] Y) (R : X' × V →L[ℝ] W)
    (bi : Bijective ((L.coprod C).prod (R.comp (p.prodMap (.id ..)))))
    (bi' : Bijective ((L'.coprod (q.comp C)).prod R)) :
    L.IsQuasiIso L' p q := by
  apply IsQuasiIso.of_cone comm
  · intro x hx hp
    have : (x,(0:V)) = 0 := bi.1 (by
      rw [map_zero]
      refine Prod.ext ?_ ?_
      · change L x + C 0 = 0; rw [hx,map_zero,add_zero]
      · change R (p x,0) = 0; rw [hp]; exact map_zero _)
    exact congrArg Prod.fst this
  · intro x' y h
    obtain ⟨⟨x,v⟩,e⟩ := bi.2 (y,R (x',0))
    have ex : L x + C v = y := congrArg Prod.fst e
    have eq : (p x,v) = (x',0) := bi'.1 (by
      refine Prod.ext ?_ (show R (p x,v) = R (x',0) from congrArg Prod.snd e)
      change L' (p x) + q (C v) = L' x' + q (C 0)
      rw [comm, ← map_add, ex, h, map_zero, map_zero, add_zero])
    have ev : v = 0 := congrArg Prod.snd eq
    rw [ev, map_zero, add_zero] at ex
    exact ⟨x,ex,congrArg Prod.fst eq⟩
  · intro y'
    obtain ⟨⟨x',v⟩,e⟩ := bi'.2 (y',0)
    exact ⟨C v,x',(add_comm ..).trans (congrArg Prod.fst e)⟩

private theorem ordinary_quasi_open
    [CompleteSpace X] [CompleteSpace X'] [CompleteSpace Y] [CompleteSpace Y']
    (hf : L.IsFredholm) (h : L.IsQuasiIso L' p q)
    {ι : Type*} {l : Filter ι}
    {Ls : ι → X →L[ℝ] Y} {Ls' : ι → X' →L[ℝ] Y'}
    {ps : ι → X →L[ℝ] X'} {qs : ι → Y →L[ℝ] Y'}
    (hl : Tendsto Ls l (𝓝 L)) (hl' : Tendsto Ls' l (𝓝 L'))
    (hp : Tendsto ps l (𝓝 p)) (hq : Tendsto qs l (𝓝 q)) :
    ∀ᶠ i in l, (∀ x, Ls' i (ps i x) = qs i (Ls i x)) →
      (Ls i).IsQuasiIso (Ls' i) (ps i) (qs i) := by
  obtain ⟨n,C,hC⟩ := hf.exists_column
  let V := Fin n → ℝ
  let I := ContinuousLinearMap.id ℝ V
  have k : (L.coprod C).IsQuasiIso (L'.coprod (q.comp C)) (p.prodMap I) q :=
    h.coprod bijective_id (fun _ => rfl)
  obtain ⟨m,R,hR⟩ := (k.isFredholm_iff.mp (hf.coprod C)).exists_row
  have bi' := (bijective_prod_iff R).mpr ⟨k.surjective_iff.mp hC,hR⟩
  have k' := k.prod (D := R) (C := R.comp (p.prodMap I))
    (r := .id ..) bijective_id (fun _ => rfl)
  have bi := k'.bijective_iff.mpr bi'
  have t : Tendsto (fun i => (ps i).prodMap I) l (𝓝 (p.prodMap I)) :=
    (hp.clmCompBlock (tendsto_const_nhds (x := fst ℝ X V))).clmProdBlock
      (tendsto_const_nhds (x := I.comp (snd ..)))
  have tc := tendsto_const_nhds (x := C) (f := l)
  have tr := tendsto_const_nhds (x := R) (f := l)
  have t₁ := (hl.clmCoprodBlock tc).clmProdBlock (tr.clmCompBlock t)
  have t₂ := (hl'.clmCoprodBlock (hq.clmCompBlock tc)).clmProdBlock tr
  filter_upwards [t₁.eventually (bijective_eventually bi),
    t₂.eventually (bijective_eventually bi')] with i b b' comm
  exact from_borders comm C R b b'

end openness

open Yamabe.Fredholm

variable {G X Y G' X' Y' : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
variable {P : OperatorPair G X Y} {Q : OperatorPair G' X' Y'}
  {a : X →L[ℝ] X'} {b : Y →L[ℝ] Y'}
  {B : X →L[ℝ] G} {C : X' →L[ℝ] G'}
  {s : X →L[ℝ] X'} {t : Y × G →L[ℝ] Y' × G'}
  {x : X ≃L[ℝ] X'} {y : Y ≃L[ℝ] Y'} {g : G ≃L[ℝ] G'}
variable {G'' X'' Y'' : Type*}
    [NormedAddCommGroup G''] [NormedSpace ℝ G'']
    [NormedAddCommGroup X''] [NormedSpace ℝ X'']
    [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']
variable {R : OperatorPair G'' X'' Y''}
  {a' : X' →L[ℝ] X''} {b' : Y' →L[ℝ] Y''}
variable [CompleteSpace G''] [CompleteSpace X''] [CompleteSpace Y'']

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] in
private theorem Augments.viaRow_lift
    (h : P.Augments Q a b P.leftInverse Q.leftInverse s t) (o : P.Orientation) :
    DetOrientation.map (P.augment P.leftInverse) (Q.augment Q.leftInverse) s t (P.viaRow P.leftInverse o) =
      Q.viaRow Q.leftInverse (P.quasiTransport Q a b o) := by
  have k := h.toIntertwines.augments_horizontalProjection h.src h.tgt h.left h.right
  rw [DetOrientation.map_congr' h.square_augment k.square_augment, quasiTransport]
  · exact Eq.symm (SignEquiv.apply_symm_apply ..)
  · intro x hx
    have hd : P.D x = 0 := congrArg Prod.fst hx
    have w := h.horizontalProjection_val hd
    rw [horizontalProjection_of_augment hx] at w
    exact w
  · intro w
    apply (h.tgt.exists_augment_iff h.right _).mpr
    obtain ⟨x,hx⟩ := h.cok_val w
    refine ⟨-x, ?_⟩
    rw [map_neg,hx,neg_sub]
    rfl

omit [CompleteSpace X] [CompleteSpace Y] in
theorem quasiTransport_id (hp : P.Free) (o : P.Orientation) :
    P.quasiTransport P (.id ..) (.id ..) o = o := by
  have k : P.Augments P (.id ..) (.id ..) P.leftInverse P.leftInverse (.id ..) (.id ..) :=
    ⟨(quasi_refl P).toIntertwines, hp, hp, hp.lift, hp.lift, fun _ => rfl,
      fun x _ => ⟨0, by simp⟩, fun y => ⟨0, by simp⟩⟩
  apply (P.viaRow P.leftInverse).injective
  rw [← k.viaRow_lift, DetOrientation.map_refl]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
private theorem QuasiIso.canon
    (h : P.QuasiIso Q a b) (hp : P.Free) (hq : Q.Free) :
    P.Augments Q a b P.leftInverse Q.leftInverse ((Q.horizontalProjection Q.leftInverse).comp a) (auxZero G G' b) :=
  h.toIntertwines.augments_horizontalProjection hp hq hp.lift hq.lift

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
private theorem QuasiIso.cq
    (h : P.QuasiIso Q a b) (hp : P.Free) (hq : Q.Free) :
    (P.augment P.leftInverse).IsQuasiIso (Q.augment Q.leftInverse) ((Q.horizontalProjection Q.leftInverse).comp a) (auxZero G G' b) :=
  (h.canon hp hq).quasi_iff.mpr h

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace X'']
    [CompleteSpace Y''] in
theorem QuasiIso.quasiTransport_trans (h : P.QuasiIso Q a b) (k : Q.QuasiIso R a' b')
    (hp : P.Free) (hq : Q.Free) (hr : R.Free) (o : P.Orientation) :
    Q.quasiTransport R a' b' (P.quasiTransport Q a b o) = P.quasiTransport R (a'.comp a) (b'.comp b) o := by
  apply (R.viaRow R.leftInverse).injective
  rw [← ((h.canon hp hq).trans (k.canon hq hr)).viaRow_lift,
    DetOrientation.map_comp (h.cq hp hq) (k.cq hq hr),
    (h.canon hp hq).viaRow_lift, (k.canon hq hr).viaRow_lift]

theorem QuasiIso.index_eq (h : P.QuasiIso Q a b) (hp : P.Free) (hq : Q.Free) :
    P.index = Q.index := by
  rw [← hp.fredholm.index_augment hp.lift.adm, ← hq.fredholm.index_augment hq.lift.adm]
  exact (h.cq hp hq).index_eq

omit [CompleteSpace X'] [CompleteSpace Y'] in
theorem QuasiIso.crossSign_quasiTransport (h : P.QuasiIso Q a b) (hp : P.Free) (hq : Q.Free)
    (hi : P.index = 0) (hs : Surjective P.D) (o : P.Orientation) :
    Q.crossSign (P.quasiTransport Q a b o) = P.crossSign o := by
  let S := DetOrientation.map (P.augment P.leftInverse) (Q.augment Q.leftInverse)
    ((Q.horizontalProjection Q.leftInverse).comp a) (auxZero G G' b)
  have plus : S (DetOrientation.plus _) = DetOrientation.plus _ :=
    DetOrientation.map_plus (hp.bijective_augment hp.lift hi hs)
  rw [crossSign, crossSign]
  change SignEquiv.pair _ _ (Q.viaRow _ _) = SignEquiv.pair _ _ (P.viaRow _ _)
  rw [SignEquiv.pair_apply,SignEquiv.pair_apply, ← (h.canon hp hq).viaRow_lift, ← plus]
  rw [S.sdiv_apply]

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] in
private theorem Free.shear_augments (hp : P.Free) {E : X →L[ℝ] G}
    (hB : P.IsLeftInverse B) (hE : P.IsLeftInverse E) :
    P.Augments P (.id ..) (.id ..) B E (P.shear B E) (.id ..) where
  toIntertwines := (quasi_refl P).toIntertwines
  src := hp
  tgt := hp
  left := hB
  right := hE
  square_augment := hp.augment_shear hE B
  ker x _ := ⟨-(B x - E x), by rw [shear_apply,map_neg]; simp⟩
  cok y := ⟨0, by simp⟩

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
private theorem Augments.reduce
    (h : P.Augments Q a b B C s t) (hq : P.QuasiIso Q a b) (o : P.Orientation)
    (src : DetOrientation.map (P.augment P.leftInverse) (P.augment B) (P.shear P.leftInverse B) (.id ..)
      (P.viaRow P.leftInverse o) = P.viaRow B o)
    (tgt : ∀ o', DetOrientation.map (Q.augment C) (Q.augment Q.leftInverse) (Q.shear C Q.leftInverse) (.id ..)
      (Q.viaRow C o') = Q.viaRow Q.leftInverse o') :
    DetOrientation.map (P.augment B) (Q.augment C) s t (P.viaRow B o) = Q.viaRow C (P.quasiTransport Q a b o) := by
  have l := h.src.shear_augments h.src.lift h.left
  have r := h.tgt.shear_augments h.right h.tgt.lift
  have w := ((l.trans h).trans r).viaRow_lift o
  have lq := l.quasi_iff.mpr (quasi_refl P)
  have rq := r.quasi_iff.mpr (quasi_refl Q)
  have k := h.quasi_iff.mpr hq
  rw [DetOrientation.map_comp (lq.trans k) rq, DetOrientation.map_comp lq k, src] at w
  apply (DetOrientation.map _ _ (Q.shear C Q.leftInverse) (.id ..)).injective
  rw [tgt]
  exact w

section lim

variable {ι : Type*} {l : Filter ι}
  {Ps : ι → OperatorPair G X Y} {Qs : ι → OperatorPair G' X' Y'}
  {A : ι → X →L[ℝ] X'} {U : ι → Y →L[ℝ] Y'}
  {o : P.Orientation} {os : ∀ i, (Ps i).Orientation}

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem Free.ta (hp : P.Free) (tp : Tendsto Ps l (𝓝 P)) :
    Tendsto (fun i => (Ps i).augment (Ps i).leftInverse) l (𝓝 (P.augment P.leftInverse)) :=
  tendsto_augment tp (hp.continuousAt_lift.tendsto.comp tp)

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace Y'] in
private theorem Free.tc (hq : Q.Free) (tq : Tendsto Qs l (𝓝 Q))
    (ha : Tendsto A l (𝓝 a)) :
    Tendsto (fun i => ((Qs i).horizontalProjection (Qs i).leftInverse).comp (A i)) l
      (𝓝 ((Q.horizontalProjection Q.leftInverse).comp a)) :=
  (tendsto_const_nhds.sub ((tendsto_iff.mp tq).1.clmCompBlock
    (hq.continuousAt_lift.tendsto.comp tq))).clmCompBlock ha

omit [CompleteSpace G] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace Y'] in
private theorem aux_tendsto (hb : Tendsto U l (𝓝 b)) :
    Tendsto (fun i => auxZero G G' (U i)) l (𝓝 (auxZero G G' b)) := by
  unfold auxZero
  have hf := hb.clmCompBlock (tendsto_const_nhds (x := ContinuousLinearMap.fst ℝ Y G))
  have t := hf.clmProdBlock
    (tendsto_const_nhds (x := (0 : Y × G →L[ℝ] G')))
  exact t

theorem QuasiIso.eventually (h : P.QuasiIso Q a b) (hp : P.Free) (hq : Q.Free)
    (hP : Tendsto Ps l (𝓝 P)) (hQ : Tendsto Qs l (𝓝 Q))
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto U l (𝓝 b)) :
    ∀ᶠ i in l, (Ps i).Free → (Qs i).Free → (Ps i).Intertwines (Qs i) (A i) (U i) →
      (Ps i).QuasiIso (Qs i) (A i) (U i) := by
  filter_upwards [ordinary_quasi_open (hp.fredholm.augmentation_fredholm hp.lift.adm) (h.cq hp hq)
    (hp.ta hP) (hq.ta hQ) (hq.tc hQ ha) (aux_tendsto hb)] with i he p q w
  have k := w.augments_horizontalProjection p q p.lift q.lift
  exact k.quasi_iff.mp (he k.square_augment)

end lim

theorem Augments.quasiTransport_viaRow (h : P.Augments Q a b B C s t) (hq : P.QuasiIso Q a b)
    (o : P.Orientation) :
    DetOrientation.map (P.augment B) (Q.augment C) s t (P.viaRow B o) = Q.viaRow C (P.quasiTransport Q a b o) := by
  exact h.reduce hq o
    (h.src.viaRow_left h.src.lift h.left o)
    (h.tgt.viaRow_left h.right h.tgt.lift)

theorem Iso.quasiTransport_eq_isoTransport (h : P.Iso Q x y g) (hp : P.Free) :
    P.quasiTransport Q x y = P.isoTransport Q x y g := by
  let C := push x g P.leftInverse
  have e (v) : C (x v) = g (P.leftInverse v) := by
    change g (P.leftInverse (x.symm (x v))) = _
    rw [x.symm_apply_apply]
  have cr : Q.IsLeftInverse C := h.left hp.lift e
  have k : P.Augments Q x y P.leftInverse C x (y.toContinuousLinearMap.prodMap g) :=
    ⟨h.quasi.toIntertwines, hp, h.free hp, hp.lift, cr,
      fun v => Prod.ext (h.eqn v) (e v),
      fun v _ => ⟨0, by rw [map_zero,sub_self]⟩,
      fun w => ⟨0, by change _ = y w - y w; rw [map_zero,sub_self]⟩⟩
  ext o
  apply (Q.viaRow C).injective
  rw [← k.quasiTransport_viaRow h.quasi]
  exact (h.isoTransport_viaRow hp.fredholm hp.lift.adm e o).symm

variable {ι : Type*} {l : Filter ι}
  {Ps : ι → OperatorPair G X Y} {Qs : ι → OperatorPair G' X' Y'}
  {A : ι → X →L[ℝ] X'} {U : ι → Y →L[ℝ] Y'}
  {o : P.Orientation} {os : ∀ i, (Ps i).Orientation}

theorem QuasiIso.pairOrientationLimit_quasiTransport (h : P.QuasiIso Q a b) (hp : P.Free)
    (hq : Q.Free)
    (hP : PairOrientationLimit l Ps os P o) (hQ : Tendsto Qs l (𝓝 Q))
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto U l (𝓝 b))
    (he : ∀ᶠ i in l, (Ps i).Free ∧ (Qs i).Free ∧ (Ps i).QuasiIso (Qs i) (A i) (U i)) :
    PairOrientationLimit l Qs (fun i => (Ps i).quasiTransport (Qs i) (A i) (U i) (os i)) Q (P.quasiTransport Q a b o) := by
  rw [pairOrientationLimit_iff_determinantLimit_via hQ hq.fredholm (he.mono fun _ w => w.2.1.fredholm)
    (hq.continuousAt_lift.tendsto.comp hQ) hq.lift.adm
    (he.mono fun _ w => w.2.1.lift.adm)]
  have t := DeterminantLimit.map (PairOrientationLimit.via_lift hP hp) (hq.ta hQ)
    (hq.tc hQ ha) (aux_tendsto hb) (h.cq hp hq)
    (he.mono fun _ w => w.2.2.cq w.1 w.2.1)
  rw [(h.canon hp hq).viaRow_lift] at t
  exact t.congr (he.mono fun i w => (w.2.2.canon w.1 w.2.1).viaRow_lift _)

end Yamabe.Gauge.OperatorPair

end

end OAI
