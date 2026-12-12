module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Lattice
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational

/-! # Backing for CM and isogeny conventions. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Independent family indexing *all* non-CM isogeny classes. -/
def Complete {ι : Type} (A : ι → AGp (Sp qbar)) : Prop :=
  Independent A ∧ ∀ B, EllipticCurve B → NonCM B → ∃! i, Isogenous B (A i)

universe u

structure ClassBacking : Prop where
  isogeny {A B} : EllipticCurve A → EllipticCurve B → ∀ f : A ⟶ B,
    f ≠ 0 ↔ IsFinite f.alg.hom ∧ Surjective f.alg.hom
  equivalence : Equivalence (fun A B : {A // EllipticCurve A} => Isogenous A.1 B.1)
  cm {A} : EllipticCurve A → ∀ τ, PeriodRatio A τ →
    (¬ NonCM A ↔ (minpoly ℚ (τ : ℂ)).natDegree = 2)
  stable {A B} : EllipticCurve A → EllipticCurve B → Isogenous A B →
    (NonCM A ↔ NonCM B)
  exists_complete : ∃ (ι : Type) (A : ι → AGp (Sp qbar)), Complete A
  extend {ι : Type u} (A : ι → AGp (Sp qbar)) :
    (∀ i, EllipticCurve (A i)) → (∀ i, NonCM (A i)) →
    Pairwise (fun i j => ¬ Isogenous (A i) (A j)) →
    ∃ (κ : Type) (B : κ → AGp (Sp qbar)) (f : ι ↪ κ), Complete B ∧ B ∘ f = A
  derivatives (τ : ℍ) :
    HasDerivAt (j ∘ ofComplex) (j' τ) τ ∧ HasDerivAt (j' ∘ ofComplex) (j'' τ) τ

open AGp
open scoped IntermediateField

namespace EllipticCurve

variable {A B C : AGp (Sp qbar)}

lemma id_ne (ha : EllipticCurve A) : 𝟙 A ≠ 0 := by
  have : Nontrivial (A.Lie fiber) := (Module.finrank_pos_iff (R := ℂ)).mp (by simp [ha.finrank])
  intro he
  have hd := congrArg (fun f => f.d fiber) he
  simp at hd
  obtain ⟨x,hx⟩ := exists_ne (0 : A.Lie fiber)
  exact hx (DFunLike.congr_fun hd x)

lemma iso_isogenous (ha : EllipticCurve A) (i : A ≅ B) : Isogenous A B :=
  ⟨i.hom,fun h => ha.id_ne (by rw [← i.hom_inv_id,h]; simp)⟩

lemma refl (ha : EllipticCurve A) : Isogenous A A :=
  ha.iso_isogenous (Iso.refl _)


variable [ExpTheory]

lemma isogeny (ha : EllipticCurve A) (hb : EllipticCurve B) (f : A ⟶ B) :
    f ≠ 0 ↔ IsFinite f.alg.hom ∧ Surjective f.alg.hom := by
  constructor
  · intro hf
    have inj : Function.Injective (f.d fiber) := (injective_iff_map_eq_zero _).mpr (by
      intro x hx
      by_contra hne
      apply hf
      apply ha.1.d_injective fiber
      obtain ⟨e,he⟩ := ha.exists_v x hne
      refine LinearMap.ext fun y => ?_
      obtain ⟨c,rfl⟩ := e.surjective y
      simp [he,hx])
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [ha.finrank,hb.finrank])).mp inj
    obtain ⟨fi,_,su⟩ := ha.1.isogeny hb.1.toGood f ⟨inj,surj⟩
    exact ⟨fi,su⟩
  · rintro ⟨_,hs⟩ rfl
    apply hb.id_ne
    exact ExpTheory.pt_ext fiber (fun y => by
      obtain ⟨x,rfl⟩ := (0 : A ⟶ B).ac_surjective fiber y
      rfl)


lemma trans (ha : EllipticCurve A) (hb : EllipticCurve B) (hc : EllipticCurve C) :
    Isogenous A B → Isogenous B C → Isogenous A C := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩
  obtain ⟨_,_⟩ := (ha.isogeny hb f).mp hf
  obtain ⟨_,_⟩ := (hb.isogeny hc g).mp hg
  exact ⟨f ≫ g, (ha.isogeny hc _).mpr (by rw [comp_alg,SFT.comp_hom]; constructor <;> infer_instance)⟩

lemma τ_mem {τ τ'} (p : Std A fiber τ) (q : Std B fiber τ')
    (ha : EllipticCurve A) (h : Isogenous A B) :
    ℚ⟮(τ : ℂ)⟯ ≤ ℚ⟮(τ' : ℂ)⟯ := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨a,b,c,d,_,ne,e⟩ := p.fraction_of_hom q ha f hf
  have hn : c * (τ' : ℂ) + d ≠ 0 := by
    simpa using (upper_ne τ' (c := c) (d := d) (by exact_mod_cast ne))
  rw [IntermediateField.adjoin_simple_le_iff,
    ← mul_div_cancel_left₀ (τ : ℂ) hn, ← e]
  exact div_mem (add_mem (mul_mem (intCast_mem ..) (IntermediateField.mem_adjoin_simple_self ℚ _))
    (intCast_mem ..)) (add_mem (mul_mem (intCast_mem ..) (IntermediateField.mem_adjoin_simple_self ℚ _))
      (intCast_mem ..))


variable [HomTheory]

lemma symm (ha : EllipticCurve A) (hb : EllipticCurve B)
    (h : Isogenous A B) : Isogenous B A := by
  obtain ⟨τ,⟨p⟩⟩ := Std.exists_std ha.1 ha.finrank
  obtain ⟨τ',⟨q⟩⟩ := Std.exists_std hb.1 hb.finrank
  obtain ⟨f,hf⟩ := h
  obtain ⟨a,b,c,d,_,ne,e⟩ := p.fraction_of_hom q ha f hf
  obtain ⟨g,hg,_⟩ := q.exists_hom p hb ha (a := d) (b := -(b : ℚ)) (c := -(c : ℚ)) (d := a)
    (by
      by_contra! wz
      simp only [neg_eq_zero, Int.cast_eq_zero] at wz
      rw [wz.1, wz.2] at e
      have := indep_rat τ (a := d) (b := 0) (c := 0) (d := b) (by simpa using e.symm)
      exact (ne.resolve_left (by simp [wz])) (by exact_mod_cast this.1))
    (by push_cast; linear_combination -e)
  exact ⟨g,hg⟩

lemma equivalence :
    Equivalence (fun A B : {A // EllipticCurve A} => Isogenous A.1 B.1) where
  refl A := A.2.refl
  symm {A B} := A.2.symm B.2
  trans {A B C} := A.2.trans B.2 C.2


omit [ExpTheory] [HomTheory] in
private lemma field_degree (z : ℂ) :
    Module.finrank ℚ ℚ⟮z⟯ = (minpoly ℚ z).natDegree := by
  by_cases hz : _root_.IsIntegral ℚ z
  · exact IntermediateField.adjoin.finrank hz
  · rw [minpoly.eq_zero hz,Polynomial.natDegree_zero]
    by_contra! he
    have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero he)
    exact hz ((IsIntegral.of_finite ℚ (⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯)).map
      (ℚ⟮z⟯.val))

lemma stable (ha : EllipticCurve A) (hb : EllipticCurve B)
    (h : Isogenous A B) : NonCM A ↔ NonCM B := by
  obtain ⟨τ,⟨p⟩⟩ := Std.exists_std ha.1 ha.finrank
  obtain ⟨τ',⟨q⟩⟩ := Std.exists_std hb.1 hb.finrank
  rw [← not_iff_not,cm_iff ha p.ratio,cm_iff hb q.ratio,
    ← field_degree,← field_degree,
    le_antisymm (ha.τ_mem p q h) (hb.τ_mem q p (ha.symm hb h))]

end EllipticCurve

lemma extend_class_list [ExpTheory] [HomTheory]
    {ι : Type u} (A : ι → AGp (Sp qbar))
    (ha : ∀ i, EllipticCurve (A i)) (hn : ∀ i, NonCM (A i))
    (sep : Pairwise (fun i j => ¬ Isogenous (A i) (A j))) :
    ∃ (κ : Type) (B : κ → AGp (Sp qbar)) (f : ι ↪ κ), Complete B ∧ B ∘ f = A := by
  classical
  let T := {E // EllipticCurve E ∧ NonCM E}
  let tag (E : T) : Set ℂ :=
    {j | ∃ F : T, Isogenous E.val F.val ∧ jInvariant F.val = j}
  have mono (E F : T) (h : Isogenous E.val F.val) :
      tag F ⊆ tag E := by
    rintro _ ⟨G,h',rfl⟩
    exact ⟨G, E.property.1.trans F.property.1 G.property.1 h h', rfl⟩
  let encode := Set.rangeFactorization tag
  have eq (E F : T) : encode E = encode F ↔ Isogenous E.val F.val := by
    rw [Subtype.ext_iff]
    constructor
    · intro e
      change tag E = tag F at e
      obtain ⟨G,h,e⟩ := (show jInvariant F.val ∈ tag E from
        e.symm ▸ (show jInvariant F.val ∈ tag F from ⟨F,F.property.1.refl,rfl⟩))
      obtain ⟨i⟩ := (G.property.1.iso F.property.1).mp e
      exact E.property.1.trans G.property.1 F.property.1 h (G.property.1.iso_isogenous i)
    · intro h
      exact subset_antisymm (mono _ _ (E.property.1.symm F.property.1 h)) (mono _ _ h)

  let a i : T := ⟨A i, ha i, hn i⟩
  let f := encode ∘ a
  have inj : Function.Injective f := fun i j e =>
    by_contra fun h => sep h ((eq (a i) (a j)).mp e)
  choose B hB h using show ∀ k, ∃ E, encode E = k ∧ ∀ i, f i = k → E = a i by
    intro k
    by_cases hm : k ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hm
      exact ⟨a i,rfl,fun j e => congrArg _ (inj e).symm⟩
    · obtain ⟨E,e⟩ := Set.rangeFactorization_surjective k
      exact ⟨E,e,fun i e => (hm ⟨i,e⟩).elim⟩
  refine ⟨_,fun k => (B k).val,⟨f,inj⟩,
    ⟨⟨fun k => (B k).property.1,fun k => (B k).property.2,?_⟩,?_⟩,
    funext fun i => congrArg Subtype.val (h _ i rfl)⟩
  · intro i j ne isog
    have := (eq (B i) (B j)).mpr isog
    rw [hB,hB] at this
    exact ne this
  · intro E e n
    let t : T := ⟨E,e,n⟩
    exact ⟨encode t,(eq t _).mp (hB _).symm,fun k g => (hB k).symm.trans ((eq t _).mpr g).symm⟩


open Filter Topology

theorem ClassBacking.assemblyStep [ExpTheory] [HomTheory] [JTheory] :
    ClassBacking.{u} where
  isogeny := EllipticCurve.isogeny
  equivalence := EllipticCurve.equivalence
  cm ha _ := cm_iff ha
  stable := EllipticCurve.stable
  extend := extend_class_list
  exists_complete := by
    obtain ⟨κ,B,_,h,_⟩ := extend_class_list Empty.elim
      (fun i => i.elim) (fun i => i.elim) (fun {i} => i.elim)
    exact ⟨κ,B,h⟩
  derivatives τ := by
    have ev : ∀ᶠ z : ℂ in 𝓝 (τ : ℂ), 0 < z.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos
    have h := (UpperHalfPlane.mdifferentiable_iff.mp JTheory.holomorphic).analyticAt ev
    have e : j' ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] deriv (j ∘ ofComplex) := ev.mono (fun z hz => by
      rw [Function.comp_apply, j', ofComplex_apply_of_im_pos hz])
    exact ⟨h.differentiableAt.hasDerivAt, (e.differentiableAt_iff.mpr h.deriv.differentiableAt).hasDerivAt⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
