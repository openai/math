module

public import OAI.NumberTheory.Transcendence.Groups.Root.Defs
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Group.Descent

/-!
# Integrating to an isogeny

Given a Lie representation of a connected linear algebraic group,
take the largest connected algebraic subgroup with Lie algebra in
its graph. Projection has finite kernel; cocharacters and additive
subgroups lift as soon as they integrate in the representation.
Thus projection is surjective if derivatives of such curves span
the Lie algebra.

Uses `lieSubgroup` from Lie/Generate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Graph is spanned by derivatives of cocharacters and integral
nilpotent directions (both halves nilpotent). -/
def FullGraph (ρ : lieOf G →ₗ⁅ℂ⁆ Matrix m m ℂ) : Prop :=
  ∀ M : Submodule ℂ (lieOf G),
    (∀ (f : ℂˣ →* G) (hf : Regular f) (g : ℂˣ →* GL m ℂ), Regular g →
      cocharDeriv g = ρ (cocharLie f hf) → cocharLie f hf ∈ M) →
    (∀ x : lieOf G, IsNilpotent x.val → IsNilpotent (ρ x) → x ∈ M) →
    ⊤ ≤ M

variable {i : Type} [Fintype i] [DecidableEq i]
variable {H : Subgroup (GL i ℂ)}

/-- Integrated graph. -/
structure Integration (ρ : lieOf G →ₗ⁅ℂ⁆ Matrix m m ℂ)
    (p : H →* G) (q : H →* GL m ℂ) : Prop extends Isogeny p where
  rep : Regular q
  deriv (x : lieOf H) : lieMatrixMap q rep x = ρ (lieMap p regular x)
  lifts (f : ℂˣ →* G) (hf : Regular f) (g : ℂˣ →* GL m ℂ) (hg : Regular g)
    (h : cocharDeriv g = ρ (cocharLie f hf)) :
    ∃ f' : ℂˣ →* H, Regular f' ∧ p.comp f' = f

section

variable {p : H →* G} {q : H →* GL m ℂ} [TangentTheory]

private lemma surj_lie (hg : ZClosed (SetLike.coe G))
    (hc : ZConnected (SetLike.coe G)) (hh : ZClosed (SetLike.coe H))
    (hp : Regular p) (hs : Surjective (lieMap p hp)) : Surjective p := by
  have := hh.affine_subgroup
  have hr : Regular (G.subtype.comp p) := hp.subtype_val
  have hle : G ≤ (G.subtype.comp p).range := by
    apply (hg.lieAPI.le_iff_lieOf_le hc hr.zClosed_monoidHom_range).mpr
    intro y hy
    obtain ⟨x,hx⟩ := hs ⟨y,hy⟩
    have hm := lieMatrixMap_mem_range _ hr x
    rwa [lieMatrixMap_subtype_comp _ hp,hx] at hm
  intro g
  obtain ⟨h,he⟩ := hle g.prop
  exact ⟨h,Subtype.ext he⟩

private lemma finite_aux (hg : ZClosed (SetLike.coe G))
    (hh : ZClosed (SetLike.coe H)) (hp : Regular p) (hq : Regular q)
    (hd : ∀ x, lieMap p hp x = 0 → lieMatrixMap q hq x = 0)
    (hi : ∀ h, p h = 1 → q h = 1 → h = 1) :
    Finite p.ker := by
  have eq : p.ker.map H.subtype ⊓ q.ker.map H.subtype = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨⟨h,h₁,rfl⟩,h',h₂,e⟩
    obtain rfl : h' = h := Subtype.ext e
    rw [hi _ h₁ h₂,map_one]
    exact one_mem _
  have h₁ : ZClosed (SetLike.coe (p.ker.map H.subtype)) :=
    hh.map_subtype (zClosed_subgroup_bot.preimage hp)
  have h₂ : ZClosed (SetLike.coe (q.ker.map H.subtype)) :=
    hh.map_subtype (zClosed_subgroup_bot.preimage hq)
  rw [← hh.lieAPI.lieMap_injective_iff hg p hp]
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hy : x.val ∈ lieOf (p.ker.map H.subtype) ⊓ lieOf (q.ker.map H.subtype) :=
    ⟨(hh.lieAPI.mem_lieOf_ker_iff_lieMap p hp x).mpr hx,
      (hh.lieAPI.mem_lieOf_ker q hq x).mpr (hd x hx)⟩
  rw [← h₁.lieAPI.lieOf_inf h₂,eq,lieOf_bot] at hy
  exact Subtype.ext hy

private lemma integration_aux {ρ : lieOf G →ₗ⁅ℂ⁆ Matrix m m ℂ}
    (hg : ZClosed (SetLike.coe G)) (hc : ZConnected (SetLike.coe G))
    (hr : FullGraph ρ)
    (hh : ZClosed (SetLike.coe H)) (hc' : ZConnected (SetLike.coe H))
    (hp : Regular p) (hq : Regular q)
    (hd : ∀ x, lieMatrixMap q hq x = ρ (lieMap p hp x))
    (hi : ∀ h, p h = 1 → q h = 1 → h = 1)
    (hl : ∀ (f : ℂˣ →* G) (hf : Regular f) (g : ℂˣ →* GL m ℂ), Regular g →
      cocharDeriv g = ρ (cocharLie f hf) →
      ∃ f' : ℂˣ →* H, Regular f' ∧ p.comp f' = f)
    (ha : ∀ (f : Multiplicative ℂ →* G) (hf : Regular f) (g : Multiplicative ℂ →* GL m ℂ),
      Regular g → additiveDeriv g = ρ (additiveLie f hf) →
      ∃ f' : Multiplicative ℂ →* H, Regular f' ∧ p.comp f' = f) :
    Integration ρ p q := by
  refine ⟨⟨hh,hc',hp, ?_,finite_aux hg hh hp hq (fun x e => by rw [hd,e,map_zero]) hi⟩,
    hq,hd,hl⟩
  apply surj_lie hg hc hh hp
  suffices ⊤ ≤ LinearMap.range (lieMap p hp).toLinearMap from
    fun _ => this Submodule.mem_top
  apply hr
  · intro f hf g hg' e
    obtain ⟨f',hf',rfl⟩ := hl f hf g hg' e
    exact ⟨_,lieMap_cocharLie p hp f' hf'⟩
  · intro x hx hr
    let f := (nilExpHom x.val hx).codRestrict G (hg.lieAPI.additive_mem _
      (regular_nilExpHom hx) (by rw [additiveDeriv_nilExpHom]; exact x.prop))
    have hf : Regular f := (regular_nilExpHom hx).subtype_mk _
    have he : additiveLie f hf = x := by
      apply Subtype.ext
      rw [coe_additiveLie]
      exact additiveDeriv_nilExpHom hx
    obtain ⟨f',hf',eh⟩ := ha f hf _ (regular_nilExpHom hr) (by rw [he, additiveDeriv_nilExpHom])
    exact ⟨_,(lieMap_additiveLie p hp f' hf').trans (by simpa only [eh])⟩

private lemma integration_pair {ρ : lieOf G →ₗ⁅ℂ⁆ Matrix m m ℂ}
    (hg : ZClosed (SetLike.coe G)) (hc : ZConnected (SetLike.coe G))
    (hr : FullGraph ρ)
    (hh : ZClosed (SetLike.coe H))
    (hp : Regular p) (hq : Regular q)
    (hi : ∀ h, p h = 1 → q h = 1 → h = 1)
    (s : G × GL m ℂ →* H) (hs : Regular s)
    (he : ∀ z, (p (s z),q (s z)) = z) :
    ∃ (K : Subgroup (GL i ℂ)) (p' : K →* G) (q' : K →* GL m ℂ),
      Integration ρ p' q' := by
  let a := ρ.comp (lieMap p hp)
  let b := lieMatrixMap q hq
  let J : LieSubalgebra ℂ (lieOf H) := {
    a.toLinearMap.eqLocus b.toLinearMap with
    lie_mem' := by
      intro x y hx hy
      change a _ = b _
      change a x = b x at hx
      change a y = b y at hy
      rw [a.map_lie,b.map_lie,hx,hy]
  }
  let L := J.map (lieOf H).incl
  let K := lieSubgroup L
  have hle : K ≤ H := lieSubgroup_le L hh (by rintro _ ⟨x,-,rfl⟩; exact x.prop)
  let j := Subgroup.inclusion hle
  have hj : Regular j := regular_subgroup_inclusion hle
  have pair {X : Type} [Group X] [Preaffine X] (f : X →* G) (hf : Regular f)
      (g : X →* GL m ℂ) (hg' : Regular g) :
      ∃ t : X →* H, Regular t ∧ p.comp t = f ∧ q.comp t = g :=
    ⟨s.comp (f.prod g),hs.comp (hf.prodMk hg'),
      MonoidHom.ext fun _ => congrArg Prod.fst (he _),
      MonoidHom.ext fun _ => congrArg Prod.snd (he _)⟩
  have lifted {X : Type} [Group X] [Preaffine X] (t : X →* H) (ht : Regular t)
      (hm : ∀ x, (t x).val ∈ K) :
      ∃ f' : X →* K, Regular f' ∧ (p.comp j).comp f' = p.comp t :=
    ⟨(H.subtype.comp t).codRestrict K hm,ht.subtype_val.subtype_mk _, rfl⟩
  refine ⟨K,p.comp j,q.comp j,integration_aux hg hc hr
    (zClosed_lieSubgroup L) (zConnected_lieSubgroup L)
    (hp.comp hj) (hq.comp hj) ?_ ?_ ?_ ?_⟩
  · intro x
    rw [lieMatrixMap_comp _ hq _ hj, lieMap_comp _ hp _ hj]
    obtain ⟨y,hy,ey⟩ := lieOf_lieSubgroup_le L x.prop
    have e : lieMap j hj x = y := Subtype.ext ((coe_lieMap_inclusion hle x).trans ey.symm)
    rw [e]
    exact Eq.symm hy
  · intro x hx hy
    exact Subtype.ext (congrArg (fun h : H => h.val) (hi (j x) hx hy))
  · intro f hf g hg' e
    obtain ⟨t,ht,rfl,rfl⟩ := pair f hf g hg'
    have hm : cocharLie t ht ∈ J := by
      change ρ (lieMap p hp _) = lieMatrixMap q hq _
      rw [lieMap_cocharLie,lieMatrixMap_cocharLie,e]
    have hm' : (cocharLie t ht).val ∈ L := ⟨_,hm,rfl⟩
    rw [coe_cocharLie] at hm'
    exact lifted _ ht (cochar_mem_lieSubgroup L (H.subtype.comp t) ht.subtype_val hm')
  · intro f hf g hg' e
    obtain ⟨t,ht,rfl,rfl⟩ := pair f hf g hg'
    have hm : additiveLie t ht ∈ J := by
      change ρ (lieMap p hp _) = lieMatrixMap q hq _
      rw [lieMap_additiveLie,lieMatrixMap_additiveLie,e]
    have hm' : (additiveLie t ht).val ∈ L := ⟨_,hm,rfl⟩
    rw [coe_additiveLie] at hm'
    apply lifted _ ht
    intro x
    refine range_le_lieSubgroup L zIrreducible_univ_additive.zConnected
      (H.subtype.comp t) ht.subtype_val ?_ ⟨x,rfl⟩
    intro D
    rw [D.eq_smul_additiveDir, ZTangent.smul_deriv]
    exact L.smul_mem _ hm'

end

theorem FullGraph.integrate [TangentTheory] {ρ : lieOf G →ₗ⁅ℂ⁆ Matrix m m ℂ}
    (hr : FullGraph ρ)
    (hg : ZClosed (SetLike.coe G)) (hc : ZConnected (SetLike.coe G)) :
    ∃ (K : Subgroup (GL (n ⊕ m) ℂ)) (p : K →* G) (q : K →* GL m ℂ), Integration ρ p q := by
  let f := glSum.comp (G.subtype.prodMap (MonoidHom.id (GL m ℂ)))
  have hf : Regular f :=
    regular_glSum.comp (regular_fst.subtype_val.prodMk regular_snd)
  have hi : Injective f := fun _ _ he =>
    have hh := glSum_injective he
    have hh' := congrArg Prod.snd hh
    Prod.ext (Subtype.ext (congrArg Prod.fst hh)) hh'
  have := hg.affine_subgroup
  have hH := hf.zClosed_monoidHom_range
  have := hH.affine_subgroup
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hs : Regular f.rangeRestrict := hf.subtype_mk _
  have hr' : Regular e.symm :=
    Regular.of_comp_surjective _ hs f.rangeRestrict_surjective
      (regular_id.congr (fun x => (e.symm_apply_apply x).symm))
  let p := (MonoidHom.fst _ _).comp e.symm.toMonoidHom
  let q := (MonoidHom.snd _ _).comp e.symm.toMonoidHom
  refine integration_pair (p := p) (q := q) hg hc hr hH hr'.fst hr'.snd ?_ _ hs e.symm_apply_apply
  intro x hx hy
  exact e.symm.injective ((show e.symm x = 1 from Prod.ext hx hy).trans (map_one e.symm).symm)

end OAI.NumberTheory.Transcendence.Groups.Root
