module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.CrystalExtract
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Coverage

/-!
# Pointwise detection for crystal compatibility

To get visible Frobenius over the algebraic p-adic field, we can check the
identities after specializing at Teichmüller points. Algebraicity (over ℚ_p)
of the given crystalline Frobenius matrix then comes for free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Groups
open OAI.NumberTheory.Transcendence.MumfordTate.F
open scoped Polynomial LaurentSeries

variable {B : L.Base} {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]
  {P : Probe B U F T} {A : Periods B (U ⊕ F ⊕ T)} {s : ℂ} {η : (U ⊕ F ⊕ T) → PowerSeries ℚ}

namespace Probe.Adapted

variable (H : P.Adapted A s) {R S : Type} [CommRing R] [Algebra ℚ R]
  [CommRing S] [Algebra ℚ S]

/-- Pairing matrix at a given point. -/
abbrev pairAt (x : R) := H.pairPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ R) x)

lemma map_pairAt (f : R →+* S) (x : R) : (H.pairAt x).map f = H.pairAt (f x) := by
  ext
  change f (Polynomial.eval₂ _ _ _) = _
  rw [Polynomial.hom_eval₂, Subsingleton.elim (f.comp _) (algebraMap ℚ S)]
  rfl

lemma map_pairLine (f : B.line.R →+* S) :
    H.pairLine.map f = H.pairAt (f B.line.t) := by
  have : f.comp (algebraMap ℚ[X] _) =
      Polynomial.eval₂RingHom (algebraMap ℚ S) (f B.line.t) := by
    apply Polynomial.ringHom_ext
    · exact DFunLike.congr_fun (Subsingleton.elim
        ((f.comp (algebraMap ℚ[X] _)).comp Polynomial.C)
        ((Polynomial.eval₂RingHom (algebraMap ℚ S) (f B.line.t)).comp Polynomial.C))
    · simp [Curves.Line.t]
  exact Matrix.ext fun _ _ => DFunLike.congr_fun this _

end Probe.Adapted

namespace Crystal

variable (H : P.Complete A s η)
  {p : ℕ} [Fact p.Prime]
  (K : SlopeKit B p)
  (G : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) (SlopeRing B p))

/-- Compatibility at Teichmüller points. -/
def Compatible (j : PadicAlgCl p →+* ℂ) (t : GL T ℂ) (μ : PadicAlgCl p) : Prop :=
  ∀ a : Integers p, IsTeich a → ∀ ha : B.Ordinary a,
    ∃ (x : PadicAlgCl p) (G₀ : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) (PadicAlgCl p)),
      algebraMap _ ℂ_[p] x = a ∧
      G₀.map (algebraMap _ ℂ_[p]) = G.map (K.point a ha) ∧
      IsGood (G₀.map j) (H.pairAt (j (x ^ p))) (H.pairAt (j x)) (j μ) (glDual t).val

include K in
theorem exists_teich : ∃ a : Integers p, IsTeich a ∧ B.Ordinary a := by
  -- use detection!
  by_contra! hn
  have := K.detect 1 0 (fun a h ha => (hn a h ha).elim)
  exact one_ne_zero this

variable {H K G}
  {j : PadicAlgCl p →+* ℂ} {t : GL T ℂ} {μ : PadicAlgCl p}

theorem Compatible.descend (h : Compatible H K G j t μ) :
    ∃ t₀ : GL T (PadicAlgCl p), GeneralLinearGroup.map j t₀ = glDual t := by
  obtain ⟨a, ha, ha'⟩ := exists_teich K
  obtain ⟨x, G₀, -, -, hg⟩ := h a ha ha'
  have he : j.mapMatrix (tblock G₀) = (glDual t).val := hg.t_eq
  have hu : IsUnit (tblock G₀) := by
    rw [isUnit_iff_isUnit_det]
    apply IsUnit.of_map j
    rw [j.map_det, he]
    exact (isUnit_iff_isUnit_det _).mp (glDual t).isUnit
  exact ⟨hu.unit, Units.ext he⟩

theorem Compatible.teich (h : Compatible H K G j t μ) {t₀ : GL T (PadicAlgCl p)}
    (ht : GeneralLinearGroup.map j t₀ = glDual t)
    {a : Integers p} (ha : IsTeich a) (ha' : B.Ordinary a) :
    IsGood (G.map (K.point a ha')) (H.pairAt ((a : ℂ_[p]) ^ p)) (H.pairAt (a : ℂ_[p]))
      (algebraMap _ _ μ) (t₀.val.map (algebraMap _ _)) := by
  obtain ⟨x, G₀, hx, hG₀, hg⟩ := h a ha ha'
  have : IsGood G₀ (H.pairAt (x ^ p)) (H.pairAt x) μ t₀.val := by
    apply IsGood.of_map j j.injective
    rw [H.map_pairAt, H.map_pairAt]
    rw [← ht] at hg
    exact hg
  have h' := this.map (algebraMap (PadicAlgCl p) ℂ_[p])
  rw [H.map_pairAt, H.map_pairAt, hG₀, map_pow, hx] at h'
  exact h'

theorem Compatible.gauge (h : Compatible H K G j t μ) (he : Preserves G η) (hm : μ ≠ 0) :
    ∃ t₀ : GL T (PadicAlgCl p), GeneralLinearGroup.map j t₀ = t ∧
      CrystalGauge H.core (GeneralLinearGroup.map (algebraMap _ ℂ_[p]) t₀) := by
  obtain ⟨t₀, ht⟩ := h.descend
  refine ⟨glDual t₀, ?_, ?_⟩
  · change glDual (GeneralLinearGroup.map j t₀) = _
    rw [ht, glDual_glDual]
  · change CrystalGauge _ (glDual (GeneralLinearGroup.map (algebraMap _ ℂ_[p]) t₀))
    apply extract K H he ((algebraMap _ ℂ_[p]).injective.ne hm |>.trans_eq (map_zero _))
    refine IsGood.of_maps (fun a : {a : Integers p // IsTeich a ∧ B.Ordinary a} =>
      (K.point a a.property.2).toRingHom) ?_ ?_
    · intro x hx
      apply K.detect
      intro a ha ha'
      rw [map_zero]
      exact hx ⟨a, ha, ha'⟩
    rintro ⟨a, ha, ha'⟩
    have pair (f : B.line.R →+* SlopeRing B p) :
        (H.pairLine.map f).map (K.point a ha').toRingHom =
          H.pairAt ((K.point a ha') (f B.line.t)) :=
      H.map_pairLine ((K.point a ha').toRingHom.comp f)
    rw [pair, pair]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, K.point_here_t, K.point_there_t,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    convert h.teich ht ha ha' using 1
    ext
    simp

theorem visible {V : Sys ⊥ T} {φ : Phi} {p : Nat.Primes}
    {K : SlopeKit B p} {G : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) (SlopeRing B p)}
    (he : Preserves G η)
    (h : ∀ ι : qbar →+* PadicAlgCl p, ∃ (j : PadicAlgCl p →+* ℂ) (μ : PadicAlgCl p),
      (∀ x, j (ι x) = x) ∧ μ ≠ 0 ∧ Compatible H K G j (V.cr φ p ι) μ) :
    Visible φ V H.core p := by
  intro ι
  obtain ⟨j,μ,hj,hm,hg⟩ := h ι
  obtain ⟨t₀,ht,ht'⟩ := hg.gauge he hm
  exact ⟨t₀,j,hj,ht,ht'⟩

end Crystal
end OAI.NumberTheory.Transcendence.MumfordTate.M
