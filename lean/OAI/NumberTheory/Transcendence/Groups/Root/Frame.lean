module

public import OAI.NumberTheory.Transcendence.Groups.Root.Descent
public import OAI.NumberTheory.Transcendence.Groups.Root.Weight
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Basic

/-!
# Presenting π₁ via Levi and torus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

variable {μ ν : ℂˣ → GL n ℂ}

namespace IsCochar

lemma one (h : IsCochar G μ) : μ 1 = 1 :=
  mul_left_cancel (by rw [← h.mul, one_mul, mul_one])

def hom (h : IsCochar G μ) : ℂˣ →* GL n ℂ where
  toFun := μ
  map_one' := h.one
  map_mul' := h.mul

def restrict (h : IsCochar G μ) : ℂˣ →* G :=
  h.hom.codRestrict G h.mem

lemma regular_hom (h : IsCochar G μ) : Regular h.hom := h.regular

lemma regular_restrict (h : IsCochar G μ) : Regular h.restrict :=
  h.regular.subtype_mk _

lemma of_hom (f : ℂˣ →* GL n ℂ) (hr : Regular f) (hm : ∀ t, f t ∈ G) :
    IsCochar G f :=
  ⟨hr,map_mul f,hm⟩

lemma of_cod (f : ℂˣ →* G) (hr : Regular f) :
    IsCochar G (fun t => (f t).val) :=
  of_hom (G.subtype.comp f) hr.subtype_val (fun _ => (f _).prop)

lemma mono (h : IsCochar G μ) (hle : G ≤ L) : IsCochar L μ :=
  ⟨h.regular,h.mul,fun t => hle (h.mem t)⟩

lemma of_mem (h : IsCochar G μ) (hm : ∀ t, μ t ∈ L) : IsCochar L μ :=
  ⟨h.regular,h.mul,hm⟩

lemma mem_deriv (h : IsCochar G μ) : cocharDeriv μ ∈ cocharacters G :=
  cocharDeriv_mem_cocharacters h.hom h.regular_hom h.mem

lemma eq_of_deriv (h : IsCochar G μ) (h' : IsCochar L ν)
    (he : cocharDeriv μ = cocharDeriv ν) : μ = ν :=
  congrArg DFunLike.coe (eq_of_cocharDeriv h.regular_hom h'.regular_hom he)

lemma of_deriv [TangentTheory] (h : IsCochar G μ)
    (hL : ZClosed (SetLike.coe L)) (hd : cocharDeriv μ ∈ lieOf L) :
    IsCochar L μ :=
  h.of_mem (hL.lieAPI.cochar_mem _ h.regular_hom hd)

lemma twisted (h : IsCochar G μ) (hq : DefinedOver ℚ (SetLike.coe G))
    (σ : GalC) : IsCochar G (Root.twisted σ μ) where
  regular := h.regular.conjugate σ
  mul s t := by simp [Root.twisted, h.mul]
  mem _ := hq σ (.rat σ) (h.mem _)

lemma conj (h : IsCochar G μ) {g} (hg : g ∈ G) : IsCochar G (fun t => g * μ t * g⁻¹) :=
  of_hom ((MulAut.conj g).toMonoidHom.comp h.hom)
    ((regular_mulAut_conj _).comp h.regular_hom)
    (fun t => G.mul_mem (G.mul_mem hg (h.mem t)) (G.inv_mem hg))

lemma exists_of_mem (ht : IsTorus T) (x : cocharacters T) :
    ∃ μ, IsCochar T μ ∧ cocharDeriv μ = x.val := by
  obtain ⟨μ,hμ,hm,he⟩ := ht.mem_cocharacters.mp x.prop
  exact ⟨_, of_hom _ hμ hm, he⟩

lemma prod (ht : IsTorus T) (h : IsCochar T μ) (h' : IsCochar T ν) :
    IsCochar T (fun t => μ t * ν t) where
  regular := h.regular.mul h'.regular
  mul s t := by rw [h.mul, h'.mul, (ht.commute (h.mem t) (h'.mem s)).mul_mul_mul_comm]
  mem t := T.mul_mem (h.mem t) (h'.mem t)

end IsCochar

namespace Generates

lemma closed (h : Generates G μ) : ZClosed (SetLike.coe G) := by
  rw [← h.eq]
  exact zClosed_zSubgroupClosureOver ..

lemma definedOver (h : Generates G μ) : DefinedOver ℚ (SetLike.coe G) := by
  rw [← h.eq]
  exact definedOver_zSubgroupClosureOver _ _

lemma connected (h : Generates G μ) : ZConnected (SetLike.coe G) := by
  have hc : ZConnected (Set.range μ) :=
    h.cochar.regular_hom.zConnected_monoidHom_range zIrreducible_univ_units.zConnected
  rw [← h.eq]
  exact hc.zSubgroupClosureOver (K := ℚ) ⟨1,h.cochar.one⟩

lemma twisted (h : Generates G μ) (σ : GalC) : IsCochar G (Root.twisted σ μ) :=
  h.cochar.twisted h.definedOver σ

lemma closure (h : Generates G μ) :
    zSubgroupClosure (⋃ σ, Set.range (Root.twisted σ μ)) = G := by
  refine Eq.trans ?_ h.eq
  rw [zSubgroupClosureOver_eq_iUnion]
  congr 1
  refine Set.iUnion_congr fun σ => ?_
  have : Nonempty (Fixes σ ℚ) := ⟨.rat σ⟩
  rw [Set.iUnion_const, ← Set.range_comp]
  exact (twist_surjective σ.symm).range_comp (twist σ ∘ μ)

end Generates

namespace Frame

lemma nonempty [LieTheory] (hG : ZClosed (SetLike.coe G)) (hc : ZConnected (SetLike.coe G)) :
    Nonempty (Frame G) := by
  obtain ⟨L,hL,-⟩ := hG.theory.exists_levi (definedOver_complex _)
  obtain ⟨T,ht⟩ := exists_isMaxTorus L
  exact ⟨⟨L,T,hG,hc,hL,ht⟩⟩

variable (F : Frame G)

lemma le : F.T ≤ G :=
  F.torus.le.trans F.levi.le

section
variable [LieTheory]

abbrev p : G →* F.L := F.levi.proj F.closed

lemma regular_p : Regular F.p := F.levi.regular_proj F.closed

lemma p_self {l} (hl : l ∈ F.L) : (F.p ⟨l,F.levi.le hl⟩).val = l :=
  congrArg Subtype.val (F.levi.proj_inclusion F.closed ⟨l,hl⟩)

lemma base : Base F.L F.T where
  closed := F.levi.closed
  reductive := F.levi.reductive
  torus := F.torus
  connected := by
    have e : (F.L.subtype.comp F.p).range = F.L := le_antisymm
      (by rintro _ ⟨g,rfl⟩; exact (F.p g).prop)
      (fun _ hl => ⟨_, F.p_self hl⟩)
    rw [← e]
    exact Regular.zConnected_monoidHom_range F.regular_p.subtype_val F.connected.univ_subgroup

lemma torus_max : IsMaxTorus G F.T := by
  refine ⟨F.torus.toIsTorus,F.le,fun S hs hts hsg => le_antisymm ?_ hts⟩
  obtain ⟨u,hu,h⟩ := F.closed.theory.conj_into_levi F.levi hs.closed hsg hs.reductive
  let v : G := ⟨u,unipotentRadical_le G hu⟩
  let f := (MulAut.conj u).toMonoidHom.comp S.subtype
  have he (t) (ht : t ∈ F.T) : u*t*u⁻¹ = t := by
    let w := Subgroup.inclusion F.le ⟨t,ht⟩
    have h1 : F.p v = 1 := (F.levi.proj_eq_one_iff F.closed v).mpr hu
    have hh : (F.p (v*w*v⁻¹)).val = _ := F.p_self (h t (hts ht))
    rw [map_mul,map_mul,map_inv,h1,inv_one,mul_one,one_mul] at hh
    exact hh.symm.trans (F.p_self (F.torus.le ht))
  have eq := F.torus.maximal f.range
    (hs.range _ ((regular_mulAut_conj _).comp regular_subtype_val))
    (fun t ht => ⟨⟨t,hts ht⟩,he t ht⟩)
    (by rintro _ ⟨s,rfl⟩; exact h s s.prop)
  intro s hs
  have hm : u*s*u⁻¹ ∈ F.T := by rw [← eq]; exact ⟨⟨s,hs⟩,rfl⟩
  rwa [mul_left_cancel (mul_right_cancel (he _ hm))] at hm

end

abbrev mkClass : cocharacters F.T →+ F.PiOne :=
  QuotientAddGroup.mk' _

lemma class_of_conj (h : IsCochar G μ) {g} (hg : g ∈ G)
    (hm : ∀ t, g * μ t * g⁻¹ ∈ F.T) :
    F.IsClass μ (F.mkClass ⟨_,((h.conj hg).of_mem hm).mem_deriv⟩) :=
  ⟨h,g,hg,hm,_,rfl,rfl⟩

lemma exists_class [TorusTheory] (h : IsCochar G μ) : ∃ x, F.IsClass μ x := by
  obtain ⟨g,hg,hm⟩ := TorusTheory.conjugate_cochar F.closed F.torus_max _ h.regular_hom h.mem
  exact ⟨_, F.class_of_conj h hg hm⟩

lemma class_of_mem (h : IsCochar F.T μ) (x : cocharacters F.T)
    (he : cocharDeriv μ = x.val) :
    F.IsClass μ (F.mkClass x) :=
  ⟨h.mono F.le,1,G.one_mem,by simpa using h.mem,x,by simpa using he.symm,rfl⟩

lemma class_surjective (x) : ∃ μ, F.IsClass μ x := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨μ,hμ,he⟩ := IsCochar.exists_of_mem F.torus.toIsTorus x
  exact ⟨μ,F.class_of_mem hμ x he⟩

lemma IsClass.conj {F : Frame G} {x} (h : F.IsClass μ x) {g} (hg : g ∈ G) :
    F.IsClass (fun t => g * μ t * g⁻¹) x := by
  obtain ⟨hμ,a,ha,hm,y,he,hx⟩ := h
  exact ⟨hμ.conj hg,a*g⁻¹,mul_mem ha (inv_mem hg),by simpa [mul_assoc] using hm,y,
    by simpa [mul_assoc] using he,hx⟩

lemma class_conj_iff {g} (hg : g ∈ G) (he : ∀ t, g * μ t * g⁻¹ = ν t) (x) :
    F.IsClass μ x ↔ F.IsClass ν x := by
  rw [← funext he]
  exact ⟨fun h => h.conj hg, fun h => by simpa [mul_assoc] using h.conj (inv_mem hg)⟩

lemma descent [TorusTheory] (hq : DefinedOver ℚ (SetLike.coe G))
    (h : IsCochar G ν) (σ τ : GalC) (he : ∀ z : ℂ, IsAlgebraic ℚ z → σ z = τ z) :
    (∃ g ∈ G, ∀ t, g * twisted σ ν t * g⁻¹ = twisted τ ν t) ∧
      ∀ x, F.IsClass (twisted σ ν) x ↔ F.IsClass (twisted τ ν) x := by
  obtain ⟨g,hg,hν⟩ := conj_cochar_descent (K := qbar)
    F.closed (fun σ _ => hq σ (.rat σ)) h.hom h.regular_hom h.mem
  have hf : Fixes (σ.trans τ.symm) (qbar) := by
    intro z
    change τ.symm (σ z.val) = z.val
    rw [he _ (mem_algebraicClosure_iff.mp z.prop), τ.symm_apply_apply]
  have hm := mul_mem (inv_mem (hq τ (.rat τ) hg)) (hq σ (.rat σ) hg)
  have he' (t) :
      ((twist τ g)⁻¹ * twist σ g) * twisted σ ν t * ((twist τ g)⁻¹ * twist σ g)⁻¹ =
        twisted τ ν t := by
    rw [_root_.mul_inv_rev,inv_inv,mul_assoc,mul_assoc,inv_mul_eq_iff_eq_mul,
      ← mul_assoc, ← mul_assoc, ← eq_mul_inv_iff_mul_eq]
    have hh := hν _ hf (twist σ.symm t)
    rw [twist_trans, twist_trans, twist_twist_symm] at hh
    apply_fun twist τ at hh
    rw [twist_twist_symm] at hh
    simp only [twist_mul,twist_inv] at hh
    exact hh
  exact ⟨⟨_,hm,he'⟩,F.class_conj_iff hm he'⟩

end Frame

end OAI.NumberTheory.Transcendence.Groups.Root
