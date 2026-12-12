module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Coordinates
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Representation.Weight
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Maximal cover basics

* cocharacters and conjugation
* lifts and rationality
* uniqueness of the maximal cover as a covering isogeny over ℚ
* replacing μ by a conjugate
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Set

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Model n}

namespace Cochar

lemma regular (μ : Cochar n ℂ) : Regular μ.hom := by
  rw [regular_iff_coeff_toRep, coeffRegular_toRep]
  simp only [hom, weightedBasisHom_apply, Units.val_mul, weightDiag_val]
  fun_prop

lemma exists_hom (f : ℂˣ →* GL n ℂ) (hf : Regular f) :
    ∃ μ : Cochar n ℂ, μ.hom = f := by
  let b := Pi.basisFun ℂ n
  obtain ⟨b', w, h⟩ := hf.coeff_toRep.exists_basis_cochar b
  let := b.invertibleToMatrix b'
  let B : GL n ℂ := unitOfInvertible (b.toMatrix b')
  have hB (j) : B.val.col j = b' j := by
    ext i
    change b.repr (b' j) i = _
    simp [b]
  refine ⟨⟨w, B⟩, MonoidHom.ext fun t => Eq.symm ?_⟩
  rw [hom, eq_weightedBasisHom_iff]
  intro i
  dsimp only
  rw [hB]
  exact h i t

lemma twist_hom (μ : Cochar n ℂ) (σ : GalC) (t : ℂˣ) :
    twist σ (μ.hom t) = (μ.map σ.toRingHom).hom (twist σ t) :=
  μ.map_hom _ t

section
variable {K : Type} [Field K] [Algebra K ℂ]

lemma equivariantOver_base (μ : Cochar n K) :
    EquivariantOver K (μ.base ℂ).hom := by
  intro σ hσ t
  unfold base
  rw [twist_hom, map_map, show σ.toRingHom.comp (algebraMap K ℂ) = _ from
    RingHom.ext hσ]

variable (K) in
lemma exists_base [IsAlgClosed K]
    (f : ℂˣ →* GL n ℂ) (hf : Regular f) (he : EquivariantOver K f) :
    ∃ μ : Cochar n K, (μ.base ℂ).hom = f := by
  obtain ⟨⟨w, B⟩, hw⟩ := exists_hom f hf
  let s := {g : GL n ℂ | ∀ t, weightedBasisHom w g t = f t}
  have hs : ZClosed s := by
    simp only [s, ofPred_forall, weightedBasisHom_apply]
    refine zClosed_iInter fun t => Regular.zClosed_eq ?_ regular_const
    fun_prop
  have hd : DefinedOver K s := by
    intro σ hσ g hg t
    obtain ⟨t, rfl⟩ := twist_surjective σ t
    rw [← he σ hσ, ← hg t]
    exact (twist_hom (n := n) ⟨w, g⟩ _ _).symm
  obtain ⟨g, hg, hr⟩ := hs.exists_isRationalPoint hd ⟨B, DFunLike.congr_fun hw⟩
  obtain ⟨b, rfl⟩ := isRationalPoint_gl_iff_range.mp hr
  exact ⟨⟨w,b⟩, MonoidHom.ext hg⟩
end

lemma gal_one (μ : Cochar n qbar) : μ.gal 1 = (μ.base ℂ).hom :=
  rfl

lemma regular_gal (μ : Cochar n qbar) (σ : GQ) : Regular (μ.gal σ) :=
  regular _

lemma gal_map (μ : Cochar n qbar) (σ τ : GQ) :
    (μ.map τ.toRingHom).gal σ = μ.gal (σ * τ) :=
  rfl

lemma twist_base (μ : Cochar n qbar) (σ : Gal(ℂ/ℚ)) (t : ℂˣ) :
    twist σ.toRingEquiv ((μ.base ℂ).hom t) =
      μ.gal (galRes σ) (twist σ.toRingEquiv t) := by
  simp only [twist_hom, gal, base, map_map]
  rw [show (algebraMap qbar ℂ).comp (galRes σ).toRingHom =
      σ.toRingHom.comp (algebraMap qbar ℂ) from RingHom.ext (coe_galRes σ)]

lemma twist_gal (μ : Cochar n qbar) (τ : Gal(ℂ/ℚ)) (σ : GQ) (t : ℂˣ) :
    twist τ.toRingEquiv (μ.gal σ t) =
      μ.gal (galRes τ * σ) (twist τ.toRingEquiv t) :=
  twist_base (μ.map σ.toRingHom) τ t

lemma gal_mem {μ : Cochar n qbar}
    (h : ∀ t, (μ.base ℂ).hom t ∈ G.pts ℂ) (σ : GQ) (t) :
    μ.gal σ t ∈ G.pts ℂ := by
  obtain ⟨τ, rfl⟩ := galRes_surjective σ
  obtain ⟨t, rfl⟩ := twist_surjective τ.toRingEquiv t
  rw [← twist_base]
  exact G.map_mem _ (h t)

end Cochar

lemma finite_connected_subsingleton {X : Type} [Preaffine X] [ZSeparated X] {s : Set X}
    (hf : s.Finite) (hc : ZConnected s) : s.Subsingleton := by
  let := zariski X
  exact hc.2.isDiscrete_iff_subsingleton.mp hf.isDiscrete

lemma eq_of_same_lift
    {X H : Type} [Group X] [Preaffine X] [RegularMul X] [RegularInv X] [ZSeparated X]
    [Group H]
    (p : X →* H) (hp : (p.ker : Set X).Finite)
    {Y : Type} [Preaffine Y]
    (hy : ZConnected (univ : Set Y))
    {f g : Y → X} (hf : Regular f) (hg : Regular g)
    (h : ∀ y, p (f y) = p (g y)) (o : Y) (ho : f o = g o) :
    f = g := by
  have hsub : ((fun y => f y * (g y)⁻¹) '' univ : Set X) ⊆ p.ker := by
    rintro _ ⟨y, _, rfl⟩
    change p (f y * (g y)⁻¹) = 1
    simp [h]
  have hs := finite_connected_subsingleton (hp.subset hsub) (hy.image (hf.mul hg.inv))
  funext y
  have e : f y * (g y)⁻¹ = f o * (g o)⁻¹ :=
    hs (mem_image_of_mem _ (mem_univ y)) (mem_image_of_mem _ (mem_univ o))
  rw [ho, mul_inv_cancel, mul_inv_eq_one] at e
  exact e

lemma Model.Good.zConnected_group (h : G.Good) :
    ZConnected (G.group ℂ : Set (GL n ℂ)) :=
  h.isGroup.coe.symm ▸ h.connected

namespace Cover

variable {c d : Cover G} {μ ν : Cochar n qbar} {μ' : Cochar (Fin c.m) qbar}

section

variable {R : Type} [CommRing R]

lemma Isogeny.surjective_hom (h : c.Isogeny R) :
    Function.Surjective h.hom := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, rfl⟩ := h.surj (h.target.mem.mp hx)
  exact ⟨⟨y, h.source.mem.mpr hy⟩, Subtype.ext rfl⟩

lemma IsHom.mem_ker_iff (h : c.IsHom R) (y) :
    y ∈ h.hom.ker ↔ y.val ∈ c.Z R :=
  ⟨fun hy => ⟨h.source.mem.mp y.prop, congrArg Subtype.val hy⟩, fun hy => Subtype.ext hy.2⟩

lemma Isogeny.finite_ker (h : c.Isogeny R) :
    (h.hom.ker : Set (c.H.group R)).Finite := by
  apply (h.finite.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
  exact fun y hy => (h.mem_ker_iff y).mp hy

end

lemma IsHom.twist_q (h : c.IsHom ℂ) (σ : GalC) {y} (hy : y ∈ c.H.pts ℂ) :
    twist σ (c.q y) = c.q (twist σ y) :=
  (h.q_map σ.toRingHom hy).symm

lemma Isogeny.ext_lift (h : c.Isogeny ℂ)
    {X : Type} [Preaffine X] (hx : ZConnected (univ : Set X))
    {f g : X → GL (Fin c.m) ℂ}
    (hf : Regular f) (hg : Regular g)
    (hf' : ∀ x, f x ∈ c.H.pts ℂ) (hg' : ∀ x, g x ∈ c.H.pts ℂ)
    (he : ∀ x, c.q (f x) = c.q (g x))
    (o : X) (ho : f o = g o) : ∀ x, f x = g x := by
  let f' (x) : c.H.group ℂ := ⟨f x, h.source.mem.mpr (hf' x)⟩
  let g' (x) : c.H.group ℂ := ⟨g x, h.source.mem.mpr (hg' x)⟩
  have e : f' = g' :=
    eq_of_same_lift h.hom h.finite_ker hx (hf.subtype_mk _) (hg.subtype_mk _)
      (fun x => Subtype.ext (he x)) o (Subtype.ext ho)
  exact fun x => congrArg Subtype.val (congrFun e x)

lemma IsLift.map (hl : c.IsLift μ μ') (h : c.IsHom ℂ) (σ : GQ) :
    c.IsLift (μ.map σ.toRingHom) (μ'.map σ.toRingHom) where
  mem := Cochar.gal_mem hl.mem σ
  q_eq t := by
    change c.q (μ'.gal σ t) = μ.gal σ t
    obtain ⟨τ, rfl⟩ := galRes_surjective σ
    obtain ⟨t, rfl⟩ := twist_surjective τ.toRingEquiv t
    rw [← Cochar.twist_base, ← Cochar.twist_base, ← h.twist_q _ (hl.mem t), hl.q_eq]

lemma IsLift.gal_lift (hl : c.IsLift μ μ') (h : c.IsHom ℂ) (σ : GQ) :
    ∃ f : ℂˣ →* c.H.group ℂ, Regular f ∧ ∀ t, c.q (f t).val = μ.gal σ t :=
  ⟨(μ'.gal σ).codRestrict _ (fun t => h.source.mem.mpr ((hl.map h σ).mem t)),
    (μ'.regular_gal σ).subtype_mk _, (hl.map h σ).q_eq⟩

lemma IsLift.unique {μ'' : Cochar (Fin c.m) qbar}
    (hl : c.IsLift μ μ') (hm : c.IsLift μ μ'') (h : c.Isogeny ℂ) :
    (μ'.base ℂ).hom = (μ''.base ℂ).hom :=
  MonoidHom.ext (h.ext_lift zIrreducible_univ_units.zConnected
    (Cochar.regular _) (Cochar.regular _) hl.mem hm.mem
    (fun t => (hl.q_eq t).trans (hm.q_eq t).symm) 1 (by simp))

lemma Isogeny.exists_lift (h : c.Isogeny ℂ)
    (f : ℂˣ →* c.H.group ℂ) (hf : Regular f)
    (he : ∀ t, c.q (f t).val = (μ.base ℂ).hom t) :
    ∃ μ', c.IsLift μ μ' := by
  let g := (c.H.group ℂ).subtype.comp f
  have hg : Regular g := hf.subtype_val
  have hmem (t) : g t ∈ c.H.pts ℂ := h.source.mem.mp (f t).prop
  change ∀ t, c.q (g t) = _ at he
  have hd : EquivariantOver qbar g := by
    intro σ hσ t
    have e := h.ext_lift zIrreducible_univ_units.zConnected
      (hg.conjugate σ) hg
      (fun _ => c.H.map_mem _ (hmem _)) hmem
      (fun _ => by
        rw [← h.twist_q _ (hmem _), he, he, μ.equivariantOver_base σ hσ, twist_twist_symm])
      1 (by simp) (twist σ t)
    rwa [twist_symm_twist] at e
  obtain ⟨μ', hμ'⟩ := Cochar.exists_base qbar g hg hd
  exact ⟨μ', fun t => by rw [hμ']; exact hmem t, fun t => by rw [hμ']; exact he t⟩

lemma Isogeny.rationalOn_lift
    {K : Type} [Field K] [Algebra K ℂ]
    {X : Type} [Preaffine X] [HasSigma X] [RationalFrame X]
    {s : Set X} (hs : ZConnected (univ : Set s)) (hd : DefinedOver K s)
    (o : s) (hox : IsRationalPoint K o.val)
    (h : c.Isogeny ℂ) {f : s → GL (Fin c.m) ℂ} (hf : Regular f)
    (hmem : ∀ x, f x ∈ c.H.pts ℂ) (hr : RationalOn K (c.q ∘ f))
    (ho : IsRationalPoint K (f o)) :
    RationalOn K f := by
  intro σ hσ x hx hx'
  have e := h.ext_lift hs
    (hf.conjugate_on σ (hd σ.symm hσ.symm)) hf
    (fun _ => c.H.map_mem _ (hmem _)) hmem
    (fun _ => by
      rw [← h.twist_q _ (hmem _)]
      apply hr.twist_eq hσ
      exact twist_twist_symm _ _)
    o (by
      rw [show (⟨_, hd σ.symm hσ.symm o.prop⟩ : s) = o from Subtype.ext (hox σ.symm hσ.symm)]
      exact ho σ hσ)
    ⟨_, hx'⟩
  simpa using e

lemma Isogeny.ext_hom
    {X : Type} [Group X] [Preaffine X] (hx : ZConnected (univ : Set X))
    (h : c.Isogeny ℂ) {f g : X →* c.H.group ℂ} (hf : Regular f) (hg : Regular g)
    (he : ∀ x, c.q (f x).val = c.q (g x).val) :
    f = g :=
  MonoidHom.ext (congrFun (eq_of_same_lift h.hom h.finite_ker hx hf hg
    (fun x => Subtype.ext (he x)) 1 (by simp)))

lemma Isogeny.rationalOn_hom
    (hc : c.Good) (h : d.Isogeny ℂ)
    {f : c.H.group ℂ →* d.H.group ℂ} (hf : Regular f)
    (he : ∀ x, d.q (f x).val = c.q x.val) :
    RationalOn ℚ (fun x : c.H.group ℂ => (f x).val) := by
  refine h.rationalOn_lift hc.upstairs.zConnected_group.univ_subgroup
    hc.iso.source.definedOver (1 : c.H.group ℂ) (fun _ _ => twist_one _) hf.subtype_val
    (fun x => h.source.mem.mp (f x).prop) ?_ ?_
  · intro σ _ x hx hx'
    rw [Function.comp_apply, Function.comp_apply, he, he]
    exact hc.iso.twist_q _ (hc.iso.source.mem.mp hx)
  · change IsRationalPoint ℚ (f 1).val
    rw [map_one]
    exact fun _ _ => twist_one _

namespace IsMaximal

lemma universal_cover (hc : c.IsMaximal μ) (hd : d.IsMaximal μ) :
    ∃! f : c.H.group ℂ →* d.H.group ℂ, Regular f ∧ ∀ x, d.q (f x).val = c.q x.val := by
  let := hd.iso.source.closed.affine_subgroup
  obtain ⟨_, hl⟩ := hd.lifts
  exact hc.universal hd.upstairs.zConnected_group.univ_subgroup hd.iso.hom hd.iso.regular
    hd.iso.surjective_hom hd.iso.finite_ker (hl.gal_lift hd.iso.toIsHom)

lemma unique (hc : c.IsMaximal μ) (hd : d.IsMaximal μ) :
    ∃! e : c.H.group ℂ ≃* d.H.group ℂ, Regular e ∧ Regular e.symm ∧
      RationalOn ℚ (fun x : c.H.group ℂ => (e x).val) ∧
      RationalOn ℚ (fun x : d.H.group ℂ => (e.symm x).val) ∧
      ∀ x, d.q (e x).val = c.q x.val := by
  obtain ⟨f, ⟨hf, ef⟩, uf⟩ := hc.universal_cover hd
  obtain ⟨g, ⟨hg, eg⟩, -⟩ := hd.universal_cover hc
  have l : g.comp f = .id _ :=
    hc.iso.ext_hom hc.upstairs.zConnected_group.univ_subgroup
      (hg.comp hf) regular_id (fun x => (eg _).trans (ef x))
  have r : f.comp g = .id _ :=
    hd.iso.ext_hom hd.upstairs.zConnected_group.univ_subgroup
      (hf.comp hg) regular_id (fun x => (ef _).trans (eg x))
  let e : c.H.group ℂ ≃* d.H.group ℂ :=
    { f with
      invFun := g
      left_inv := DFunLike.congr_fun l
      right_inv := DFunLike.congr_fun r }
  refine ⟨e, ⟨hf, hg, hd.iso.rationalOn_hom hc.toGood hf ef,
    hc.iso.rationalOn_hom hd.toGood hg eg, ef⟩, ?_⟩
  rintro e' ⟨he, _, _, _, he'⟩
  have heq := DFunLike.congr_fun (uf e'.toMonoidHom ⟨he, he'⟩)
  exact DFunLike.ext _ _ heq

end IsMaximal
end Cover

lemma lift_conjugate
    {H X Y : Type} [Group H] [Group X] [Preaffine X]
    [RegularMul X] [RegularInv X] [Preaffine Y] [Group Y]
    {G' : Subgroup H} (p : X →* G') (hs : Function.Surjective p)
    {a b : Y →* H} {g : H} (hg : g ∈ G') (hb : ∀ y, b y = g * a y * g⁻¹)
    (ha : ∃ f : Y →* X, Regular f ∧ ∀ y, (p (f y)).val = a y) :
    ∃ f : Y →* X, Regular f ∧ ∀ y, (p (f y)).val = b y := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨x, hx⟩ := hs ⟨g, hg⟩
  refine ⟨(MulAut.conj x).toMonoidHom.comp f, ?_, fun y => ?_⟩
  · change Regular (fun y => x * f y * x⁻¹)
    fun_prop
  · change (p (x * f y * x⁻¹)).val = b y
    rw [map_mul, map_mul, map_inv, hx, hb, ← he]
    rfl

lemma Cochar.gal_conjugate {μ ν : Cochar n qbar} {g} (hg : g ∈ G.pts ℂ)
    (h : ∀ t, (ν.base ℂ).hom t = g * (μ.base ℂ).hom t * g⁻¹) (σ : GQ) :
    ∃ g ∈ G.pts ℂ, ∀ t, ν.gal σ t = g * μ.gal σ t * g⁻¹ := by
  obtain ⟨τ, rfl⟩ := galRes_surjective σ
  refine ⟨twist τ.toRingEquiv g, G.map_mem _ hg, fun t => ?_⟩
  obtain ⟨t, rfl⟩ := twist_surjective τ.toRingEquiv t
  rw [← twist_base, ← twist_base, h, twist_mul, twist_mul, twist_inv]

namespace Cover

variable {c : Cover G} {μ ν : Cochar n qbar}

lemma IsMaximal.of_conj (hc : c.IsMaximal μ) {g} (hg : g ∈ G.pts ℂ)
    (h : ∀ t, (ν.base ℂ).hom t = g * (μ.base ℂ).hom t * g⁻¹) :
    c.IsMaximal ν where
  toGood := hc.toGood
  lifts := by
    obtain ⟨_, hl⟩ := hc.lifts
    obtain ⟨f, hf, he⟩ := lift_conjugate hc.iso.hom hc.iso.surjective_hom
      (G.pts_subset hg) h (hl.gal_lift hc.iso.toIsHom 1)
    exact hc.iso.exists_lift f hf he
  universal hx p hp hs hf hl := hc.universal hx p hp hs hf (fun σ => by
    obtain ⟨g, hg, h⟩ := Cochar.gal_conjugate hg h σ
    refine lift_conjugate p hs ((G.group ℂ).inv_mem (G.pts_subset hg)) ?_ (hl σ)
    simp [h, mul_assoc])

lemma IsMaximal.map (hc : c.IsMaximal μ) (σ : GQ) :
    c.IsMaximal (μ.map σ.toRingHom) where
  toGood := hc.toGood
  lifts := hc.lifts.elim fun _ hl => ⟨_, hl.map hc.iso.toIsHom σ⟩
  universal hx p hp hs hf hl := hc.universal hx p hp hs hf (fun τ => by
    simpa only [Cochar.gal_map, inv_mul_cancel_right] using hl (τ * σ⁻¹))

end Cover

end OAI.NumberTheory.Transcendence.MumfordTate.J
