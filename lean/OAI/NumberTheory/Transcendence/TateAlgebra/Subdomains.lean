module

public import OAI.NumberTheory.Transcendence.TateAlgebra.UniversalProperty
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Affinoid subdomains

Geometric presentation of the spectrum. Opens are subsets saturated
for equality of the underlying maximal ideal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s : Flavor} {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {ι : Type} [Finite ι]

variable {Ω : Type} [Field Ω] [Algebra K Ω]

/-- Universal property (two flavours) of an affinoid subdomain,
with its representing morphism. -/
structure DomainRep (s : Flavor) (f : A →ₐ[K] B) (D : Set (A →ₐ[K] Ω)) : Prop where
  source : Aff s K A
  target : Aff s K B
  sat {x y : A →ₐ[K] Ω} : RingHom.ker x = RingHom.ker y → x ∈ D → y ∈ D
  maps (y : B →ₐ[K] Ω) : y.comp f ∈ D
  lift {C : Type} [CommRing C] [Algebra K C] : Aff s K C →
    ∀ p : A →ₐ[K] C, (∀ z : C →ₐ[K] Ω, z.comp p ∈ D) → ∃! q : B →ₐ[K] C, q.comp f = p

def Subdomain (s : Flavor) (D : Set (A →ₐ[K] Ω)) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (f : A →ₐ[K] B), DomainRep s f D

namespace DomainRep

variable {f : A →ₐ[K] B} {D : Set (A →ₐ[K] Ω)}

lemma subdomain (h : DomainRep s f D) : Subdomain s D := ⟨B, _, _, f, h⟩

variable {C : Type} [CommRing C] [Algebra K C]

lemma cancel (h : DomainRep s f D) (c : Aff s K C) (g g' : B →ₐ[K] C)
    (e : g.comp f = g'.comp f) : g = g' :=
  (h.lift c (g.comp f) (fun z => h.maps (z.comp g))).unique rfl e.symm

lemma unique {g : A →ₐ[K] C} (h : DomainRep s f D) (k : DomainRep s g D) :
    ∃ e : B ≃ₐ[K] C, e.toAlgHom.comp f = g := by
  obtain ⟨q,hq,_⟩ := h.lift k.target _ k.maps
  obtain ⟨r,hr,_⟩ := k.lift h.target _ h.maps
  refine ⟨AlgEquiv.ofAlgHom q r ?_ ?_, hq⟩
  · exact k.cancel k.target _ _ (by rw [AlgHom.comp_assoc,hr,hq]; rfl)
  · exact h.cancel h.target _ _ (by rw [AlgHom.comp_assoc,hq,hr]; rfl)

variable [Algebra.IsAlgebraic K Ω]

lemma point_lift_range (h : DomainRep s f D) {x} (hx : x ∈ D) :
    ∃ q : B →ₐ[K] x.range, q.comp f = x.rangeRestrict := by
  have a := h.source.of_surjective _ x.rangeRestrict_surjective
  refine (h.lift a _ (fun z => h.sat ?_ hx)).exists
  refine (max_ker x).eq_of_le (max_ker (z.comp x.rangeRestrict)).ne_top ?_
  exact fun t ht =>
    show z _ = 0 from (congrArg z (show x.rangeRestrict t = 0 from Subtype.ext ht)).trans (map_zero z)

omit [Algebra.IsAlgebraic K Ω] in
lemma point_unique_aux (h : DomainRep s f D) (x : A →ₐ[K] Ω)
    (q : B →ₐ[K] x.range) (hq : q.comp f = x.rangeRestrict) (y : B →ₐ[K] Ω) (e : y.comp f = x) :
    y = x.range.val.comp q := by
  have l : x.range ≤ y.range := by rw [← e]; rintro _ ⟨a,rfl⟩; exact ⟨_,rfl⟩
  have a := h.target.of_surjective _ y.rangeRestrict_surjective
  have k : y.rangeRestrict = (Subalgebra.inclusion l).comp q := by
    refine h.cancel a _ _ ?_
    rw [AlgHom.comp_assoc,hq]
    exact AlgHom.ext fun i => Subtype.ext (DFunLike.congr_fun e i)
  exact congrArg y.range.val.comp k

lemma point_lift (h : DomainRep s f D) {x} (hx : x ∈ D) :
    ∃! y : B →ₐ[K] Ω, y.comp f = x := by
  obtain ⟨q,hq⟩ := h.point_lift_range hx
  exact ⟨_, congrArg x.range.val.comp hq, h.point_unique_aux x q hq⟩

lemma point_unique (h : DomainRep s f D) (y z : B →ₐ[K] Ω) (e : y.comp f = z.comp f) :
    y = z :=
  (h.point_lift (h.maps y)).unique rfl e.symm

lemma point_range (h : DomainRep s f D) (y : B →ₐ[K] Ω) :
    y.range = (y.comp f).range := by
  obtain ⟨q,hq⟩ := h.point_lift_range (h.maps y)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b,rfl⟩
    change y b ∈ _
    rw [DFunLike.congr_fun (h.point_unique_aux _ q hq y rfl) b]
    exact (q b).property
  · rintro _ ⟨a,rfl⟩; exact ⟨_,rfl⟩

omit [IsUltrametricDist K] [Algebra.IsAlgebraic K Ω] in
lemma ker_aut (σ : Ω ≃ₐ[K] Ω) (y : B →ₐ[K] Ω) :
    RingHom.ker (σ.toAlgHom.comp y) = RingHom.ker y :=
  RingHom.ker_comp_of_injective y.toRingHom (f := σ.toAlgHom.toRingHom) σ.injective

variable [IsAlgClosed Ω]

lemma trans (h : DomainRep s f D) {g : B →ₐ[K] C} {E : Set (B →ₐ[K] Ω)}
    (k : DomainRep s g E) :
    DomainRep s (g.comp f) ((fun y => y.comp f) '' E) where
  source := h.source
  target := k.target
  sat := by
    rintro _ _ eq ⟨y,hy,rfl⟩
    obtain ⟨σ,rfl⟩ := conjugate _ _ eq.le
    exact ⟨σ.toAlgHom.comp y,k.sat (ker_aut σ y).symm hy,rfl⟩
  maps z := ⟨_, k.maps z, rfl⟩
  lift a p hp := by
    obtain ⟨q,hq,hq'⟩ := h.lift a p fun z => by
      obtain ⟨y,_,e⟩ := hp z
      exact e ▸ h.maps y

    obtain ⟨r,hr,hr'⟩ := k.lift a q fun z => by
      obtain ⟨y,hy,e⟩ := hp z
      rw [← h.point_unique y (z.comp q) ((e).trans (congrArg z.comp hq.symm))]
      exact hy
    exact ⟨r, (congrArg (·.comp f) hr).trans hq, fun r₂ e => hr' r₂ (hq' (r₂.comp g) e)⟩

lemma trans_subdomain (h : DomainRep s f D) {E : Set (B →ₐ[K] Ω)} (k : Subdomain s E) :
    Subdomain s ((fun y => y.comp f) '' E) := by
  obtain ⟨_,_,_,_,k⟩ := k
  exact (h.trans k).subdomain

end DomainRep

namespace Flavor

variable [CompleteSpace K] {κ : Type} [Finite κ]

omit [CompleteSpace K] [Finite κ] in
lemma quotientMap (I : Ideal (s.Ball κ K)) : IsQuotientMap (Ideal.Quotient.mkₐ K I) :=
  QuotientAddGroup.isQuotientMap_mk I.toAddSubgroup

lemma continuous_rigid (I : Ideal (rigid.Ball κ K)) (f : rigid.Ball ι K →ₐ[K] rigid.Ball κ K ⧸ I) :
    Continuous f := by
  refine f.toLinearMap.continuous_of_seq_closed_graph fun u x y hx hy => ?_
  refine (Aff.ball.quotient I).detect fun p l => ?_
  have cy : Continuous (l ∘ p) := (quotientMap I).continuous_iff.mpr
    (rigid.testsContinuous _ (p.comp (Ideal.Quotient.mkₐ K I)) l)
  have cx := rigid.testsContinuous _ (p.comp f) l
  exact tendsto_nhds_unique ((cy.tendsto _).comp hy) ((cx.tendsto _).comp hx)

variable [ProperSpace K] (E : Type) [NormedField E] [NormedAlgebra K E]
  [IsAlgClosed E] [Algebra.IsAlgebraic K E]

include E

lemma continuous_to_rigid (I : Ideal (rigid.Ball κ K)) (f : s.Ball ι K →ₐ[K] rigid.Ball κ K ⧸ I) :
    Continuous f := by
  have a := Aff.ball.quotient I
  obtain ⟨p,e⟩ := a.free (f ∘ s.X) (Ω := E) (fun i x => s.point_norm (x.comp f) i)
  have eq : f = p.comp rigidIncl := by
    refine a.hom_ext fun i => ?_
    have : rigidIncl (s.X i : s.Ball ι K) = rigid.X i := s.incl_X i (K := K)
    rw [AlgHom.comp_apply,this,e]; rfl
  rw [eq]
  exact (continuous_rigid I p).comp (s.isometry (ι := ι) (K := K)).continuous

/-- Morphisms are automatically continuous for quotient norms. -/
lemma automatic {t : Flavor} (I : Ideal (s.Ball ι K)) (J : Ideal (t.Ball κ K))
    (f : s.Ball ι K ⧸ I →ₐ[K] t.Ball κ K ⧸ J) :
    Continuous f := by
  obtain ⟨p,_,iso,_⟩ := completion J
  refine iso.isEmbedding.isInducing.continuous_iff.mpr ((quotientMap I).continuous_iff.mpr ?_)
  exact continuous_to_rigid E _ ((p.comp f).comp (Ideal.Quotient.mkₐ K I))

end Flavor

end OAI.NumberTheory.Transcendence.TateAlgebra
