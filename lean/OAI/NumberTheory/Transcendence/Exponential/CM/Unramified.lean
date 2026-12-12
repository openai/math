module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift

/-!
# An inertia criterion

Let f be an endomorphism of an algebraic group over a number field K,
with a smooth proper model. Let V be a valuation on qbar integral on
the base of the model. Suppose that Lie over ℂ is spanned by eigenvectors
with eigenvalues in Vˣ. Then inertia fixes the kernel of f.

Proof: inertia gives equality after reduction. To lift, check f is
étale near zero in the model. By smoothness it suffices to check
bijectivity at the V-valued point. The latter follows by integral
linear algebra and the eigenvalue hypothesis.

This will be applied with an endomorphism of the form f − [a] with
varying integer a.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open CategoryTheory AlgebraicGeometry Peak AGp

section Linear
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module ℂ N]

private lemma bijective_of_split
    (f : M →ₗ[R] M) {π : R →+* ℂ} (j : M →ₛₗ[π] N) (hi : Function.Injective j)
    (g : N →ₗ[ℂ] N) (hg : ∀ x, g (j x) = j (f x))
    {ι : Type} [Fintype ι] (h : ∀ z, ∃ v : ι → N, (∑ i, v i) = z ∧
      ∀ i, ∃ c : Rˣ, g (v i) = π c • v i) :
    Function.Bijective f := by
  classical
  suffices H : ∀ (s : Finset ι) (x : M) (v : ι → N), ∑ i ∈ s, v i = j x →
      (∀ i, ∃ c : Rˣ, g (v i) = π c • v i) →
      (f x = 0 → x = 0) ∧ x ∈ LinearMap.range f by
    have e (x : M) : (f x = 0 → x = 0) ∧ x ∈ LinearMap.range f :=
      let ⟨_, hv, he⟩ := h (j x)
      H _ x _ hv he
    exact ⟨(injective_iff_map_eq_zero f).mpr fun x => (e x).1, fun x => (e x).2⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x v e _
    have := hi (show j x = j 0 by simpa using e.symm)
    simp [this]
  | @insert i s his ih =>
    intro x v e hv
    obtain ⟨c,hc⟩ := hv i
    let w := fun k => π c • v k - g (v k)
    have hw : ∑ k ∈ s, w k = j ((c : R) • x - f x) := by
      have wi : w i = 0 := sub_eq_zero.mpr hc.symm
      rw [← zero_add (∑ k ∈ s, w k), ← wi, ← Finset.sum_insert his]
      unfold w
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, e, hg, map_sub,
        map_smulₛₗ]
    have hw' : ∀ k, ∃ d : Rˣ, g (w k) = π d • w k := by
      intro k
      obtain ⟨d,hd⟩ := hv k
      refine ⟨d, ?_⟩
      unfold w
      rw [hd, map_sub, map_smul, map_smul, hd, smul_sub,
        smul_comm (π c) (π d)]
    obtain ⟨h1,h2⟩ := ih _ _ hw hw'
    constructor
    · intro hx
      rw [hx, sub_zero] at h1
      have h3 := h1 (by rw [map_smul, hx, smul_zero])
      simpa [smul_smul] using congrArg ((c⁻¹ : Rˣ).val • ·) h3
    · have h3 : (c : R) • x ∈ LinearMap.range f :=
        by simpa using add_mem h2 (show f x ∈ LinearMap.range f from ⟨_,rfl⟩)
      simpa [smul_smul] using Submodule.smul_mem _ (c⁻¹ : Rˣ).val h3

end Linear

open IsLocalRing (residue)

variable {S : Scheme.{0}} {B : AGp S} {V : ValuationSubring qbar}

private lemma vals [IsProper B.alg.π] (s : S.pt V) {t : S.pt qbar}
    (e : s.map V.subtype = t) : Function.Bijective (B.map _ e) := by
  have h (y : B.pt t) : ∃! x, B.map _ e x = y := by
    obtain ⟨x,⟨hx,he⟩,hu⟩ := B.alg.π.existsUnique_val s y.val (y.property.trans e.symm)
    exact ⟨⟨x,hx⟩, pt.ext he, fun z hz => pt.ext
      (hu z.val ⟨z.property, congrArg pt.val hz⟩)⟩
  exact ⟨fun _ _ he => (h _).unique he rfl, fun y => (h y).exists⟩

private lemma ker_red [Smooth B.alg.π] {s : S.pt V} (F : B.End)
    (hb : Function.Bijective (F.d s)) (x : B.pt s)
    (h : F.pt s x = 0) (hr : B.map (residue V) rfl x = 0) : x = 0 := by
  have he : F.alg.hom.EtaleAt (0 : B.pt s).val.support := by
    refine (Scheme.Hom.etaleAt_iff_bijective_relD F.alg.over (alg_zero F s)
      (B.alg.π.smoothAt _) (B.alg.π.smoothAt _)).mpr ?_
    exact (Lie.tanEquiv B s).bijective.comp (hb.comp (Lie.tanEquiv B s).symm.bijective)
  refine Eq.symm (pt.ext (he.ext_local (p := residue V) rfl ?_ ?_))
  · exact congrArg pt.val ((map_zero (B.map (residue V) (s := s) rfl)).trans hr.symm)
  · rw [alg_val, alg_val, map_zero, h]

private lemma fixed_val [IsProper B.alg.π] [Smooth B.alg.π]
    {s : S.pt V} {t : S.pt qbar} (e : s.map V.subtype = t)
    (F : B.End) (hb : Function.Bijective (F.d s))
    (g : qbar →+* qbar) (hg : t.map g = t)
    (τ : V →+* V) (hs : s.map τ = s)
    (ht : V.subtype.comp τ = g.comp V.subtype)
    (hr : (residue V).comp τ = residue V)
    (y : B.pt t) (hy : F.pt t y = 0) : B.map _ hg y = y := by
  obtain ⟨x,rfl⟩ := (vals (B := B) s e).surjective y
  have hx : F.pt s x = 0 := (vals s e).injective (by rw [← F.naturality, hy, map_zero])
  have h : B.map _ hs x = x := by
    refine sub_eq_zero.mp (ker_red F hb _ ?_ ?_)
    · rw [map_sub, F.naturality, hx, map_zero, sub_zero]
    · rw [map_sub, sub_eq_zero, map_map]
      exact DFunLike.congr_fun (map_congr hr) _
  refine Eq.trans ?_ (congrArg _ h)
  rw [map_map, map_map]
  exact DFunLike.congr_fun (map_congr ht.symm) _

public theorem inertia_fixed
    {R : Type} [CommRing R] {K : IntermediateField ℚ ℂ} [NumberField K]
    {A : AGp (Sp K)} {B : AGp (Sp R)}
    {φ : R →+* K} (c : Cart (Sp.map φ) A B) [Smooth B.alg.π] [IsProper B.alg.π]
    {f : A.End} {F : B.End} (hc : c.Comm c f F)
    (V : ValuationSubring qbar) (hv : ∀ a, inclQbar K (φ a) ∈ V)
    (σ : GK K)
    (τ : V →+* V) (ht : V.subtype.comp τ = (σ : GQ).toAlgHom.toRingHom.comp V.subtype)
    (hr : (residue V).comp τ = residue V)
    {ι : Type} [Fintype ι]
    (h : ∀ z, ∃ v : ι → A.Lie (fiber K), (∑ i, v i) = z ∧
      ∀ i, ∃ u : (↥V)ˣ, f.d _ (v i) = ((u.val.val : qbar) : ℂ) • v i) :
    ∀ x, f.pt _ x = 0 → A.galPt σ x = x := by
  let s := Sp.pt (((inclQbar K).toRingHom.comp φ).codRestrict V hv)
  let t := (Sp.map φ).pt (bar K)
  have e : s.map V.subtype = t := by simp [s, t, bar]; rfl
  let g := (σ : GQ).toAlgHom.toRingHom
  have hg : t.map g = t := by
    unfold t g
    rw [← Scheme.pt.pt_map, bar_gal σ]
  have hs : s.map τ = s := by
    simp [s]
    congr 1
    refine RingHom.ext fun x => Subtype.ext ?_
    have := DFunLike.congr_fun ht (((inclQbar K).toRingHom.comp φ).codRestrict V hv x)
    exact this.trans ((mem_GK_iff_incl K).mp σ.property (φ x))
  have hb : Function.Bijective (F.d s) := by
    let π := (algebraMap qbar ℂ).comp V.subtype
    have eπ : s.map π = (Sp.map φ).pt (fiber K) := by
      unfold t at e
      rw [← bar_complex, Scheme.pt.pt_map, ← e, Scheme.pt.map_map]
    refine bijective_of_split _ ((c.d (s := fiber K) rfl).symm.toLinearMap.comp (B.lieMap π eπ))
      ((c.d (s := fiber K) rfl).symm.injective.comp (lieMap_injective π
        ((algebraMap qbar ℂ).injective.comp Subtype.val_injective) eπ))
      (f.d _) (fun w => ?_) h
    apply (c.d rfl).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hc.d,
      LinearEquiv.apply_symm_apply, d_lieMap]
  intro x hx
  apply (c.pt rfl).injective
  rw [galPt, c.pt_map rfl rfl g (bar_gal σ) hg]
  exact fixed_val e F hb g hg τ hs ht hr _ (by rw [← hc.pt, hx, map_zero])

end OAI.NumberTheory.Transcendence.Exponential
