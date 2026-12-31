module

import OAI.NumberTheory.Langlands.LocalArcExists
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Read
public import OAI.NumberTheory.Langlands.Gal
import OAI.NumberTheory.Langlands.PrimeSummable

/-! Field readout via subgroup restriction even accounting for the ambiguity
left after the rational tests. -/

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open Langlands

open _root_.NumberField Langlands.LocalWeil

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [GenuineLocal K] [HasCoeff K]

section
variable {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v)

omit [FullLocalBasic K] [GenuineLocal K] [HasCoeff K] in
private lemma first {X : URep.Class (RZ K)} {D} (h : Recovers X D) :
    D.b (v.p, 1) = (X.dual.euler.roots v).sum := by simp [h.powers]


end

public theorem guesses
    (ht : ∀ X : URep.Class (RZ K), X.Simple → Moving X → ∃ D, Recovers X D)
    (hf : ∀ {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v), FiniteRecovery P)
    (ha : ∀ v, ArchRecovery K qi v) :
    Guesses K := by
  have iff {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) X :
      Detector v P.D X ↔ Marks P X := by
    constructor
    · rintro ⟨h1,h2,h3,D,hd,he,hD⟩
      refine ⟨h1,h2,h3,?_⟩
      obtain ⟨z, hz, hn⟩ := h3
      obtain ⟨D',rh⟩ := ht X h1 ⟨z,hz.2.1,hn⟩
      obtain rfl := rh.unique D hd _ (isSparse_of_finite Set.finite_empty)
        (he.mono (fun w hw _ => by
          obtain ⟨f,hf⟩ := nonempty_frobs K (.id ℚ) w
          exact ⟨f,hf,hw f hf⟩))
      rwa [← first rh]
    · intro h
      obtain ⟨D,rh⟩ := ht X h.simple (h.moving P)
      exact ⟨h.simple,h.dim,h.sees,D,rh.good,rh.cofinite,(first rh).trans h.trace⟩
  refine ⟨iff, fun {v} P => ?_, fun {v} P => ?_⟩
  · refine ⟨P.genuineLocFin_injective, P.genuineLocFin_mem, P.gal_genuineLocFin,
      fun X h w => ?_, (hf P).image.symm⟩
    exact (((hf P).kernel X ((iff P X).mp h) _).mpr ⟨w,rfl⟩).2
  · exact ⟨P.locInf_mem, P.gal_locInf, fun w e he z =>
      (((ha v).complex P w e he z _).mp rfl).2.2⟩

private lemma finite_inner
    (hg : Guesses K)
    {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) (r : FiniteRecovery P)
    (f) (hf : FiniteGuess v P.D P.loc f) :
    ∃ c, ∀ w u, f (w,u) = P.genuineLocFin (w,c*u*c⁻¹) := by
  obtain ⟨Y,_,_,m⟩ := r.exists_detector
  have d := (hg.detector _ _).mpr m
  have fw w : P.genuineLocFin (w,1) = f (w,1) :=
    (r.weil _ m _ _).mpr ⟨hf.range _, hf.kernel _ d _, hf.galois _⟩
  obtain ⟨c,_,fc⟩ := r.inner (f.comp (.inr ..))
    (fun _ _ e => congrArg Prod.snd (hf.injective e)) hf.deligne
  change ∀ u, f (1,u) = _ at fc
  exact ⟨c, fun w u => by
    conv_lhs => rw [show (w,u) = (w,1)*(1,u) by simp, map_mul, ← fw, fc, ← map_mul]
    simp⟩

variable [ComponentArtin K]

omit [GenuineLocal K] in
private lemma arch_inner
    {v : InfinitePlace ℚ} (P : Prolong K (.id ℚ) v) (r : ArchRecovery K qi v)
    (f) (hf : ArchGuess v P.D P.loc f) :
    ∃ c, toGalois _ c = 1 ∧ ∀ x, f x = P.locInf (c*x*c⁻¹) := by
  obtain ⟨w,e,he⟩ := r.orients (embedding P)
  have hz z : P.locInf (ofComplex _ z) = f (ofComplex _ z) := by
    refine (r.complex P w e he z _).mpr ⟨hf.range _, ?_, hf.eval w e he z⟩
    rw [hf.galois, toGalois_ofComplex, map_one]
  obtain ⟨c,hn,h⟩ := r.inner P f.toMonoidHom hf.range hf.galois (fun z => (hz z).symm)
  refine ⟨c, ?_, h⟩
  apply P.galMap_loc_injective
  rw [← P.gal_locInf, map_one]
  let j := ClosureHom.id ℚ
  apply j.injective_galMap j.finite
  rw [ZF.galMap_gal, map_one]
  exact ComponentArtin.ker_eq.ge hn.2

public theorem readout
    (hf : ∀ {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v), FiniteRecovery P)
    (ha : ∀ v, ArchRecovery K qi v) (hg : Guesses K)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (h : Restriction K ι) (a : MotionArc K (.id ℚ) ι)
    (ht : Transports K (.id ℚ) ι a) :
    Read K ι where
  toRestriction := h
  read_finite v P w Q he g hc hs f hguess := by
    obtain ⟨c,hc'⟩ := h.finite v P w Q he g hc hs
    obtain ⟨d,hd⟩ := finite_inner hg P (hf P) f hguess
    refine ⟨d⁻¹*c, fun x u => ?_⟩
    rw [hd, hc', show d * (d⁻¹*c*u*(d⁻¹*c)⁻¹)*d⁻¹ = c*u*c⁻¹ by group]
  read_infinite v P w Q he g hc hs f hguess := by
    obtain ⟨z,hz⟩ := h.infinite v P w Q he g hc hs
    obtain ⟨d,h1,hd⟩ := arch_inner P (ha v) f hguess
    obtain ⟨b,rfl⟩ := (ht.range_infinite v w g hc d).mpr (.inr h1)
    let c := ofComplex w.Comp z
    refine ⟨b⁻¹*c, fun x => ?_⟩
    rw [hd, ← map_inv, ← map_mul, ← map_mul,
      show b * (b⁻¹*c*x*(b⁻¹*c)⁻¹)*b⁻¹ = c*x*c⁻¹ by group]
    exact hz x

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
