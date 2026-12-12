module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Spec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverGenerate
import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Universal and geometric properties of the maximal Hodge cover

Bridges between the Hodge cover in `Spec` (characterized by its
universal property over ℚ), its geometric property over ℂ, and
`Cover.IsMaximal`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Set

variable {n : Type} [DecidableEq n] [Fintype n]
variable (H : Subgroup (GL n ℂ)) (μ : ℂˣ → GL n ℂ)
variable {m : Type} [DecidableEq m] [Fintype m]
variable {D : Subgroup (GL m ℂ)} (π : D →* GL n ℂ)

/-- A Hodge cover with the geometric property. -/
structure GeoHodge : Prop extends HodgeCover H μ π where
  universal
    {X : Type} [Group X] [Preaffine X] [RegularMul X] [RegularInv X] [Affine X]
    (hx : ZConnected (univ : Set X))
    (q : X →* GL n ℂ) (hq : Regular q) (hs : q.range = H)
    (hf : (q.ker : Set X).Finite)
    (hl : ∀ σ : GalC, ∃ ν : ℂˣ →* X, Regular ν ∧ ∀ t, q (ν t) = twist σ (μ (twist σ.symm t))) :
    ∃ f : D →* X, Regular f ∧ ∀ y, q (f y) = π y

/-- In the generating setting, the maximal Hodge cover is geometrically maximal. -/
class GeomMaximalTheory : Prop where
  geo
    {n : Type} [DecidableEq n] [Fintype n]
    {H : Subgroup (GL n ℂ)} {μ : ℂˣ →* GL n ℂ}
    (hμ : Regular μ) (h : zSubgroupClosureOver ℚ (range μ) = H)
    {m : Type} [DecidableEq m] [Fintype m]
    {D : Subgroup (GL m ℂ)} {π : D →* GL n ℂ} :
    MaxHodgeCover H μ π → GeoHodge H μ π

variable {H μ π}

namespace HodgeCover
variable (h : HodgeCover H μ π)
include h

lemma lifts_twist (σ : GalC) :
    ∃ ν : ℂˣ →* D, Regular ν ∧ ∀ t, π (ν t) = twist σ (μ (twist σ.symm t)) := by
  obtain ⟨ν,hr,he⟩ := h.lifts
  let ν' : ℂˣ →* D :=
    { toFun := fun t => ⟨twist σ (ν (twist σ.symm t)).val, h.source_rat σ (Fixes.rat _) (ν _).prop⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp [twist_mul]) }
  refine ⟨ν', (hr.subtype_val.conjugate σ).subtype_mk _, fun t => ?_⟩
  rw [← he]
  exact (h.rational.twist_eq (Fixes.rat _) rfl).symm

variable {k : Type} [DecidableEq k] [Fintype k]
variable {D' : Subgroup (GL k ℂ)} {π' : D' →* GL n ℂ} (h' : HodgeCover H μ π')

include h' in
lemma rational_lift (f : D →* D') (hr : Regular f) (he : ∀ y, π' (f y) = π y) :
    RationalOn ℚ (fun y => (f y).val) := by
  intro σ hσ x hx hx'
  let g (y : D) : D' :=
    ⟨twist σ (f ⟨_, h.source_rat σ.symm hσ.symm y.prop⟩).val, h'.source_rat σ hσ (f _).prop⟩
  have hg : Regular g :=
    (hr.subtype_val.conjugate_on σ (h.source_rat σ.symm hσ.symm)).subtype_mk _
  have ee : g = (f : D → D') := by
    refine eq_of_same_lift π' h'.ker_finite h.connected.univ_subgroup hg hr (fun y => ?_) 1 ?_
    · rw [← h'.rational.twist_eq hσ (show _ = (g y).val from rfl), he, he]
      exact h.rational.twist_eq hσ (twist_twist_symm _ _)
    · simp [g]
      exact show twist σ (f 1).val = 1 by simp
  simpa [g] using congrArg Subtype.val (congrFun ee ⟨_, hx'⟩)

lemma surjective_lift
    {X : Type} [Group X] [Preaffine X] [RegularMul X] [RegularInv X] [Affine X]
    (hx : ZConnected (univ : Set X))
    (q : X →* GL n ℂ) (hs : q.range = H) (hf : (q.ker : Set X).Finite)
    (f : D →* X) (hr : Regular f) (he : ∀ y, q (f y) = π y) :
    Function.Surjective f := by
  let := h.source.affine_subgroup
  refine MonoidHom.range_eq_top.mp
    (eq_top_of_lifts q hx hf hr.zClosed_monoidHom_range ?_)
  rw [hs, ← h.surjects]
  rintro _ ⟨y,rfl⟩
  exact ⟨_, ⟨_,rfl⟩, he y⟩

lemma unique_lift
    {X : Type} [Group X] [Preaffine X] [RegularMul X] [RegularInv X] [Affine X]
    (q : X →* GL n ℂ) (hf : (q.ker : Set X).Finite)
    (f g : D →* X) (hr : Regular f) (he : ∀ y, q (f y) = π y)
    (hr' : Regular g) (he' : ∀ y, q (g y) = π y) : f = g :=
  DFunLike.coe_injective (eq_of_same_lift q hf h.connected.univ_subgroup hr hr'
    (fun y => (he y).trans (he' y).symm) 1 (by simp))

lemma maximal_of_exists
    (he : ∀ {k : Type} [DecidableEq k] [Fintype k]
      {D' : Subgroup (GL k ℂ)} (π' : D' →* GL n ℂ), HodgeCover H μ π' →
      ∃ f : D →* D', Regular f ∧ ∀ y, π' (f y) = π y) :
    MaxHodgeCover H μ π where
  toHodgeCover := h
  dominates π' h' := by
    let := h'.source.affine_subgroup
    obtain ⟨f,hr,hf⟩ := he π' h'
    exact ⟨f, hr, h.rational_lift h' f hr hf,
      h.surjective_lift h'.connected.univ_subgroup π' h'.surjects h'.ker_finite f hr hf,
      hf, fun g hg heg => h.unique_lift π' h'.ker_finite g f hg heg hr hf⟩

lemma identity : HodgeCover H μ H.subtype := by
  rw [← h.surjects]
  refine ⟨h.regular.zClosed_range_subgroup h.source, h.rational.definedOver_range h.source_rat, ?_,
    regular_subtype_val, fun _ _ _ _ _ => rfl, Subgroup.range_subtype _, ?_, ?_, ?_⟩
  · simpa using h.connected.univ_subgroup.image h.regular
  · simp
  · simp
  · obtain ⟨ν,hr,he⟩ := h.lifts
    exact ⟨π.rangeRestrict.comp ν, (h.regular.comp hr).subtype_mk _, he⟩

end HodgeCover

lemma MaxHodgeCover.hodgeMaximal_iff (h : MaxHodgeCover H μ π) :
    HodgeMaximal H μ ↔ Function.Injective π := by
  constructor
  · intro hm
    obtain ⟨f,-,-,hs,hf,-⟩ := hm.dominates π h.toHodgeCover
    intro x y
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    rw [hf,hf]
    exact fun he => congrArg f (Subtype.ext he)
  intro hi
  have h0 := h.identity
  let := h0.source.affine_subgroup
  let := h.source.affine_subgroup
  let e : D ≃* H := MulEquiv.ofBijective
    (π.codRestrict H (fun y => h.surjects ▸ ⟨y,rfl⟩)) (by
      refine ⟨fun _ _ he => hi (congrArg Subtype.val he), fun y => ?_⟩
      obtain ⟨x,hx⟩ : y.val ∈ π.range := h.surjects.symm ▸ y.prop
      exact ⟨x, Subtype.ext hx⟩)
  have hr : Regular e := h.regular.subtype_mk _
  refine h0.maximal_of_exists (fun π' h' => ?_)
  obtain ⟨f,hfr,_,_,hf,_⟩ := h.dominates π' h'
  exact ⟨f.comp e.symm.toMonoidHom, hfr.comp hr.symm_mulEquiv, fun y =>
    (hf _).trans (congrArg Subtype.val (e.apply_symm_apply y))⟩

lemma GeoHodge.maximal (h : GeoHodge H μ π) :
    MaxHodgeCover H μ π := by
  refine h.maximal_of_exists (fun q hq => ?_)
  let := hq.source.affine_subgroup
  exact h.universal hq.connected.univ_subgroup q hq.regular hq.surjects hq.ker_finite hq.lifts_twist

lemma MaxHodgeCover.geo_of (h : MaxHodgeCover H μ π)
    {k : Type} [DecidableEq k] [Fintype k]
    {D' : Subgroup (GL k ℂ)} {π' : D' →* GL n ℂ}
    (h' : GeoHodge H μ π') : GeoHodge H μ π where
  toHodgeCover := h.toHodgeCover
  universal hx q hq hs hf hl := by
    obtain ⟨f,hr,-,-,he,-⟩ := h.dominates π' h'.toHodgeCover
    obtain ⟨g,hg,hge⟩ := h'.universal hx q hq hs hf hl
    exact ⟨g.comp f, hg.comp hr, fun y => (hge _).trans (he y)⟩

private lemma lift_conj
    {X : Type} [Group X] [Preaffine X] [RegularMul X]
    (q : X →* GL n ℂ)
    {ν : ℂˣ → GL n ℂ}
    {g} (hg : g ∈ q.range)
    (he : ∀ t, μ t = g * ν t * g⁻¹)
    (hl : ∃ f : ℂˣ →* X, Regular f ∧ ∀ t, q (f t) = ν t) :
    ∃ f : ℂˣ →* X, Regular f ∧ ∀ t, q (f t) = μ t := by
  obtain ⟨x,rfl⟩ := hg
  obtain ⟨f,hr,hf⟩ := hl
  exact ⟨(MulAut.conj x).toMonoidHom.comp f,
    (regular_const.mul hr).mul regular_const, fun t => by simp [he,hf]⟩

namespace Cover.IsMaximal
variable {G : Model n} {c : Cover G} {a : Cochar n qbar}

lemma geo (hc : c.IsMaximal a)
    (he : ∃ g ∈ G.pts ℂ, ∀ t, μ t = g * (a.base ℂ).hom t * g⁻¹) :
    GeoHodge (G.group ℂ) μ ((G.group ℂ).subtype.comp hc.iso.hom) where
  source := hc.iso.source.closed
  source_rat := hc.iso.source.definedOver
  connected := hc.upstairs.zConnected_group
  regular := hc.iso.regular.subtype_val
  rational σ _ x hx _ := hc.iso.twist_q _ (hc.iso.source.mem.mp hx)
  surjects := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hc.iso.surjective_hom]
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  ker_finite := hc.iso.finite_ker.subset (fun _ hz => Subtype.ext hz)
  central z hz y :=
    Subtype.ext (hc.iso.central ⟨hc.iso.source.mem.mp z.prop,hz⟩ (hc.iso.source.mem.mp y.prop))
  lifts := by
    obtain ⟨g,hg,h⟩ := he
    obtain ⟨_,hl⟩ := hc.lifts
    refine lift_conj _ ?_ h (hl.gal_lift hc.iso.toIsHom 1)
    obtain ⟨x,hx⟩ := hc.iso.surjective_hom ⟨g, G.pts_subset hg⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  universal hx q hq hs hf hl := by
    let q' := q.codRestrict (G.group ℂ) (fun x => hs ▸ ⟨x,rfl⟩)
    have hsur : Function.Surjective q' := by
      intro y
      obtain ⟨x,hx⟩ : y.val ∈ q.range := hs.symm ▸ y.prop
      exact ⟨x, Subtype.ext hx⟩
    have hfin : (q'.ker : Set _).Finite :=
      hf.subset fun x hz => congrArg Subtype.val (hz : q' x = 1)
    refine (hc.universal hx q' (hq.subtype_mk _) hsur hfin (fun σ => ?_)).exists
    obtain ⟨g,hg,h⟩ := he
    obtain ⟨σ,rfl⟩ := galRes_surjective σ
    have hmem : (twist σ.toRingEquiv g)⁻¹ ∈ q.range :=
      hs.symm ▸ (G.group ℂ).inv_mem (G.pts_subset (G.map_mem _ hg))
    refine lift_conj q hmem (fun t => ?_) (hl σ.toRingEquiv)
    rw [h, twist_mul, twist_mul, twist_inv, Cochar.twist_base, twist_twist_symm]
    simp [mul_assoc]

end Cover.IsMaximal
end OAI.NumberTheory.Transcendence.MumfordTate.J
