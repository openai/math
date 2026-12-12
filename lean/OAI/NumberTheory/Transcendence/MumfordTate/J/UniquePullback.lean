module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueAlgebra
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-! # Pullbacks

The identity component of the pullback, over ℚ and embedded
block diagonally. Used both in functoriality and uniqueness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n']
    {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m']
    {H' : Subgroup (GL m' ℂ)}

variable {p : H →* G} {p' : H' →* G}

/-- Properties of the connected pullback used here. -/
structure ConnectedPullback (p : H →* G) (p' : H' →* G)
    {D : Subgroup (GL (m ⊕ m') ℂ)} (e : D →* H) (e' : D →* H') : Prop where
  first : RationalCover e
  second : QSurjection e'
  agree (x) : p (e x) = p' (e' x)
  separate {x} : e x = 1 → e' x = 1 → x = 1
  cochar (ν : ℂˣ →* H) (ν' : ℂˣ →* H') (hν : Regular ν) (hν' : Regular ν')
    (h : ∀ t, p (ν t) = p' (ν' t)) :
    ∃ f : ℂˣ →* D, Regular f ∧ ∀ t, e (f t) = ν t

private lemma restrict (hz : ZClosed (SetLike.coe G)) (hd : DefinedOver ℚ (SetLike.coe G))
    (hc : QConnected G') {q : G →* G'} (hr : Regular q)
    (hq : RationalOn ℚ (fun x => (q x).val)) (hs : Surjective q) :
    QSurjection (q.comp (Subgroup.inclusion (zIdentityComponent_le G))) where
  source := ⟨hz.zIdentityComponent, hd.zIdentityComponent, zConnected_zIdentityComponent G⟩
  regular := hr.comp (regular_subtype_val.subtype_mk _)
  rational := hq.subset (zIdentityComponent_le G)
  surjective y := by
    have := hc.closed.affine_subgroup
    have h := hr.map_zIdentityComponent_range hz
    rw [MonoidHom.range_eq_top.mpr hs,
      (show ZConnected (SetLike.coe (⊤ : Subgroup G')) from
        hc.connected.univ_subgroup).zIdentityComponent_eq] at h
    obtain ⟨x,hx,rfl⟩ := h.symm ▸ (show y ∈ (⊤ : Subgroup G') from trivial)
    exact ⟨⟨x.val,hx⟩, rfl⟩

private lemma finish (hc : QConnected H) (hp' : RationalCover p')
    {D : Subgroup (GL (m ⊕ m') ℂ)} (hz : ZClosed (SetLike.coe D))
    (hd : DefinedOver ℚ (SetLike.coe D))
    {q : D →* H} (hr : Regular q) (hq : RationalOn ℚ (fun x => (q x).val)) (hs : Surjective q)
    {q' : D →* H'} (hr' : Regular q') (hq' : RationalOn ℚ (fun x => (q' x).val)) (hs' : Surjective q')
    (agree : ∀ x, p (q x) = p' (q' x))
    (hi : ∀ x y, q x = q y → q' x = q' y → x = y)
    (lift : ∀ (ν : ℂˣ →* H) (ν' : ℂˣ →* H'), Regular ν → Regular ν' →
      (∀ t, p (ν t) = p' (ν' t)) → ∃ f : ℂˣ →* D, Regular f ∧ ∀ t, q (f t) = ν t) :
    ConnectedPullback p p' (q.comp (Subgroup.inclusion (zIdentityComponent_le D)))
      (q'.comp (Subgroup.inclusion (zIdentityComponent_le D))) where
  first := by
    let i := Subgroup.inclusion (zIdentityComponent_le D)
    apply (restrict hz hd hc hr hq hs).cover
    let f : (q.comp i).ker → p'.ker := fun x => ⟨q' (i x), by
      have : q (i x) = 1 := x.prop
      exact MonoidHom.mem_ker.mpr (by rw [← agree, this, map_one])⟩
    have := hp'.finite
    apply Finite.of_injective f
    intro x y he
    have hx : q (i x) = 1 := x.prop
    have hy : q (i y) = 1 := y.prop
    exact Subtype.ext (Subtype.ext (congrArg (fun x : D => x.val)
      (hi _ _ (hx.trans hy.symm) (congrArg Subtype.val he))))
  second := restrict hz hd hp'.surjection.source hr' hq' hs'
  agree _ := agree _
  separate {x} hx hx' :=
    Subtype.ext (congrArg (fun x : D => x.val) (hi _ _ (hx.trans (map_one q).symm)
      (hx'.trans (map_one q').symm)))
  cochar ν ν' hν hν' h := by
    obtain ⟨f,hf,ef⟩ := lift ν ν' hν hν' h
    have hsub := (zIrreducible_univ_units.zConnected.image hf.subtype_val).subset_zIdentityComponent
      (G := D) (Set.image_subset_iff.mpr (fun t _ => (f t).prop)) ⟨1, trivial, by simp⟩
    exact ⟨(D.subtype.comp f).codRestrict _ (fun t => hsub ⟨t,trivial,rfl⟩),
      hf.subtype_val.subtype_mk _, ef⟩

theorem QSurjection.exists_pullback (hp : QSurjection p) (hp' : RationalCover p') :
    ∃ (D : Subgroup (GL (m ⊕ m') ℂ)) (e : D →* H) (e' : D →* H'),
      ConnectedPullback p p' e e' := by
  let K : Subgroup (H × H') :=
    (p.comp (MonoidHom.fst H H')).eqLocus (p'.comp (MonoidHom.snd H H'))
  let l := (MonoidHom.fst H H').comp K.subtype
  let r := (MonoidHom.snd H H').comp K.subtype
  have hl : Regular l := regular_fst.comp regular_subtype_val
  have hr : Regular r := regular_snd.comp regular_subtype_val
  have := hp.source.closed.affine_subgroup
  have := hp'.closed.affine_subgroup
  have hk : ZClosed (SetLike.coe K) :=
    (hp.regular.comp regular_fst).zClosed_eq (hp'.regular.comp regular_snd)
  have := hk.affine_subgroup
  let i := glSum.comp ((H.subtype.comp l).prod (H'.subtype.comp r))
  have hi : Regular i := regular_glSum.comp (hl.subtype_val.prodMk hr.subtype_val)
  have hz : ZClosed (SetLike.coe i.range) := hi.zClosed_monoidHom_range
  have := hz.affine_subgroup
  let j := MulEquiv.ofBijective i.rangeRestrict ⟨by
    intro x y h
    have h' : ((l x).val, (r x).val) = ((l y).val, (r y).val) :=
      glSum_injective (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj h').1) (Subtype.ext (Prod.mk.inj h').2)),
    i.rangeRestrict_surjective⟩
  have hj : Regular j := hi.subtype_mk _
  let q := l.comp j.symm.toMonoidHom
  let q' := r.comp j.symm.toMonoidHom
  have he (y : i.range) : glSum ((q y).val, (q' y).val) = y.val :=
    congrArg Subtype.val (j.apply_symm_apply y)
  have rat : RationalOn ℚ (fun x => ((q x).val, (q' x).val)) := by
    intro σ hσ x hx hx'
    apply glSum_injective
    rw [← equivariant_glSum ℚ σ hσ, he, he]
  obtain ⟨hq,hq'⟩ := rationalOn_prod_iff.mp rat
  have hd : DefinedOver ℚ (SetLike.coe i.range) := by
    intro σ hσ
    rintro _ ⟨x,rfl⟩
    let y : H := ⟨_, hp.source.defined σ hσ (l x).prop⟩
    let y' : H' := ⟨_, hp'.defined σ hσ (r x).prop⟩
    have hxx : p (l x) = p' (r x) := x.prop
    have hy : p y = p' y' := Subtype.ext <| calc
      _ = twist σ (p (l x)).val := (hp.rational.twist_eq hσ rfl).symm
      _ = twist σ (p' (r x)).val := by rw [hxx]
      _ = _ := hp'.rational.twist_eq hσ rfl
    exact ⟨⟨(y,y'),hy⟩, (equivariant_glSum ℚ σ hσ ((l x).val, (r x).val)).symm⟩
  refine ⟨_, _, _, finish (q := q) (q' := q') hp.source hp' hz hd
    (hl.comp hj.symm_mulEquiv) hq ?_ (hr.comp hj.symm_mulEquiv) hq' ?_
    (fun x => (j.symm x).prop) ?_ ?_⟩
  · refine Surjective.comp (g := l) ?_ j.symm.surjective
    intro x
    obtain ⟨y,e⟩ := hp'.surjective (p x)
    exact ⟨⟨(x,y),e.symm⟩, rfl⟩
  · refine Surjective.comp (g := r) ?_ j.symm.surjective
    intro y
    obtain ⟨x,e⟩ := hp.surjective (p' y)
    exact ⟨⟨(x,y),e⟩, rfl⟩
  · intro x y h h'
    exact j.symm.injective (Subtype.ext (Prod.ext h h'))
  · intro ν ν' hν hν' h
    let m := (ν.prod ν').codRestrict K h
    exact ⟨j.toMonoidHom.comp m, hj.comp ((hν.prodMk hν').subtype_mk _),
      fun t => congrArg l (j.symm_apply_apply (m t))⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J
