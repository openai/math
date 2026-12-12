module

public import OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Specialization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.Flat
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Squares
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Polynomials
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover

/-!
# Returning from the spread to K

For patches over desks. Lexical support for *Arithmetic estimates* §8, spread-level
interpretations. Builds on MarkedSystems, PeriodRelations and earlier Sol.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection

open MarkedSystems Function
open scoped TensorProduct

variable {K : IntermediateField ℚ ℂ} {D : Desk K} {J : Hall}
variable {σ : Type}

namespace Landfall

@[expose] public section

/-- Projection from the marked fiber in the spread. -/
def loc (f : Hom J D) (x : {x : J.Mark // f.pt (J.loc x) = D.a}) :
    {y : J.Pt // f.pt y = D.a} :=
  ⟨J.loc x, x.2⟩

def Marking (f : Hom J D) : Prop :=
  letI := f.ψ.toAlgebra
  letI := D.val.toAlgebra
  let P := K ⊗[D.A] J.A
  IsLocalHomeomorph (loc f) ∧ Surjective (loc f) ∧
  ∃ e : Sol (algebraMap K ℂ) P ≃ₜ {y : J.Pt // f.pt y = D.a},
    (∀ x b, (e x).val b = x (1 ⊗ₜ b)) ∧
    (∀ x, (∀ b, (e x).val b ∈ K) ↔ (∀ a, x a ∈ K))

open MvPolynomial

/-- Coordinate tuple on K-parameter space. -/
def tuple (f : Hom J D) (t : σ → J.A) :
    letI := f.ψ.toAlgebra
    letI := D.val.toAlgebra
    MvPolynomial σ K →ₐ[K] (K ⊗[D.A] J.A) :=
  letI := f.ψ.toAlgebra
  letI := D.val.toAlgebra
  aeval (fun i => 1 ⊗ₜ t i)

def Chart (f : Hom J D) (t : σ → J.A) : Prop :=
  letI := f.ψ.toAlgebra
  letI := D.val.toAlgebra
  (tuple f t).toRingHom.Etale

def Sheet (f : Hom J D) (t : σ → J.A) : Prop :=
  letI := f.ψ.toAlgebra
  letI := D.val.toAlgebra
  ∃ g : MvPolynomial σ K, g ≠ 0 ∧
    ∃ v : Localization.Away g →+* (K ⊗[D.A] J.A),
      v.comp (algebraMap (MvPolynomial σ K) _) = (tuple f t).toRingHom ∧
      v.Finite ∧ v.Etale ∧ Surjective (PrimeSpectrum.comap v)

end

public theorem marking (f : Hom J D) (same : J.E = D.E) : Marking f := by
  let := f.ψ.toAlgebra
  let := D.val.toAlgebra
  refine ⟨(J.covering.restrictPreimage {y | f.pt y = D.a}).isLocalHomeomorph, ?_, ?_⟩
  · rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := J.surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  let Q := Sol ((algebraMap K ℂ).comp D.val) J.A
  have em (y : Q) (d) : y (f.ψ d) = D.a d := (y.commutes d).trans (D.eq d)
  have inc : Surjective (IntermediateField.inclusion f.le) := by
    intro x
    exact ⟨⟨x.val, same ▸ x.property⟩, rfl⟩
  let y' (y : Q) : J.Pt := ⟨y.toRingHom, by
    rintro c; obtain ⟨c, rfl⟩ := inc c
    rw [← f.comm, Sol.coe_toRingHom, em, D.a.commutes]; rfl⟩
  let h : Q ≃ₜ {y : J.Pt // f.pt y = D.a} :=
    { toFun y := ⟨y' y, Sol.ext (em y)⟩
      invFun y := ⟨y.val.toRingHom, fun d =>
        (DFunLike.congr_fun y.2 d).trans (D.eq d).symm⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := Continuous.subtype_mk
        ((Sol.continuous_iff y').2 fun a =>
          show Continuous (fun y : Q => y a) from Sol.continuous_apply _) _
      continuous_invFun := (Sol.continuous_iff _).2 fun a =>
        show Continuous ((fun y : J.Pt => y a) ∘ Subtype.val) from
          (Sol.continuous_apply _).comp continuous_subtype_val }
  refine ⟨Sol.tensorHomeomorph.trans h, fun _ _ => rfl, fun x =>
    ⟨?_, fun hx b => hx (1 ⊗ₜ b)⟩⟩
  intro hx a
  induction a using TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add]; exact K.add_mem i j
  | tmul c b =>
    rw [show c ⊗ₜ[D.A] b = c • (1 ⊗ₜ b) by simp [TensorProduct.smul_tmul'],
      Sol.map_smul]
    exact K.mul_mem c.2 (hx b)

open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel MvPolynomial

lemma tuple_sq (f : Hom J D) (t : σ → J.A) :
    letI := f.ψ.toAlgebra
    letI := D.val.toAlgebra
    RSq (eval₂Hom f.ψ t) (map D.val) Algebra.TensorProduct.includeRight.toRingHom
      (tuple f t).toRingHom := by
  let := f.ψ.toAlgebra
  let := D.val.toAlgebra
  have s := (RSq.tensor D.A K J.A).flip
  have p := Generation.Display.polynomial_square (ι := σ) D.val
  apply p.cancel
  · rw [show (eval₂Hom f.ψ t).comp C = f.ψ by ext; simp,
      show (tuple f t).toRingHom.comp C = algebraMap K _ by ext; simp [tuple]]
    exact s
  · ext x <;> simp [tuple]
    exact RingHom.congr_fun s.sq _

public theorem chart (f : Hom J D) (t : σ → J.A)
    (h : (eval₂Hom f.ψ t).Etale) : Chart f t :=
  letI := f.ψ.toAlgebra
  letI := D.val.toAlgebra
  (tuple_sq f t).etale h

variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

lemma insertOpen {x : A →+* B} {a : A →+* A'} {b : B →+* B'} {x' : A' →+* B'}
    (s : RSq x a b x') {g : A} {v : Localization.Away g →+* B}
    (hv : v.comp (algebraMap A _) = x) :
    ∃ v' : Localization.Away (a g) →+* B', v'.comp (algebraMap A' _) = x' ∧
      ∃ c, RSq v c b v' := by
  subst x
  have h := Open.of_isLocalization (B := Localization.Away g) g
  have k := Open.of_isLocalization (B := Localization.Away (a g)) (a g)
  obtain ⟨c,e⟩ := h.lift ((algebraMap _ _).comp a) k.unit
  have r := h.rsq k e
  obtain ⟨v', m, n⟩ := r.lift (b.comp v) x' (by rw [RingHom.comp_assoc]; exact s.sq)
  subst x'
  exact ⟨v', rfl, c, r.cancel s m.symm⟩

lemma faithful (v : A →+* B) (finite : v.Finite) (etale : v.Etale) (inj : Injective v) :
    v.FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨?_, finite.to_isIntegral.comap_surjective inj⟩
  algebraize [v]; exact Algebra.Smooth.flat A B

lemma ne (g : A) [Nontrivial B] (v : Localization.Away g →+* B) : g ≠ 0 :=
  fun e => ((Open.of_isLocalization g).unit.map v).ne_zero (by subst g; rw [map_zero, map_zero])

public theorem sheet {f : Pass J D} {t : σ → J.A} (h : Cover f t) :
    Sheet f.toHom t := by
  let := f.ψ.toAlgebra
  let := D.val.toAlgebra
  obtain ⟨g, v, hv, finite, etale, inj⟩ := h.finite
  obtain ⟨v', hv', _, s⟩ := insertOpen (tuple_sq f.toHom t) hv
  exact ⟨_, (map_ne_zero_iff _ (map_injective _ D.inj)).2 (ne _ v), v', hv',
    s.property RingHom.finite_isStableUnderBaseChange finite, s.etale etale,
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
      (s.property RingHom.FaithfullyFlat.isStableUnderBaseChange
        (faithful _ finite etale inj))).2⟩

lemma ff {v : A →+* B} (etale : v.Etale) (sur : Surjective (PrimeSpectrum.comap v)) :
    v.FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨?_, sur⟩
  algebraize [v]; exact Algebra.Smooth.flat _ _

variable [IsAlgClosed K]

lemma hits {f : Pass J D} {t : σ → J.A} (h : Cover f t) (s : Set K) (hs : s.Infinite) :
    ∃ x ∈ atK f, ∀ i, ∃ ζ ∈ s, J.loc x (t i) = ζ := by
  let := f.ψ.toAlgebra
  let := D.val.toAlgebra
  obtain ⟨g, ng, v, hv, finite, etale, sur⟩ := sheet h
  obtain ⟨u, mem, nz⟩ : ∃ u ∈ Set.pi Set.univ (fun _ => s), eval u g ≠ 0 := by
    by_contra! hn
    exact ng (MvPolynomial.funext_set _ (fun _ => hs) fun u hu =>
      by rw [hn u hu, map_zero])
  obtain ⟨p, ep⟩ := (Open.of_isLocalization (B := Localization.Away g) g).lift _ nz.isUnit
  have ff := ff etale sur
  obtain ⟨w, hw⟩ := lift_algClosed_of_integral finite.to_isIntegral p
    (by rw [(RingHom.ker_eq_bot_iff_eq_zero v).mpr fun a ha => ff.injective (by rwa [map_zero])]
        exact bot_le)
  have he : w.comp (tuple f.toHom t).toRingHom = MvPolynomial.eval u := by
    rw [← hv, ← RingHom.comp_assoc, hw, ep]
  let y : Sol (algebraMap K ℂ) (K ⊗[D.A] J.A) :=
    ⟨(algebraMap K ℂ).comp w, fun r =>
      congrArg (algebraMap K ℂ) (by simpa [tuple] using RingHom.congr_fun he (C r))⟩
  obtain ⟨_, surj, e, eq, eqK⟩ := marking f.toHom h.same
  obtain ⟨x, hx⟩ := surj (e y)
  refine ⟨x, ⟨x.2, ?_⟩, ?_⟩
  · change ∀ b, (loc _ x).val b ∈ K
    rw [hx]
    exact (eqK y).2 fun a => (w a).2
  · intro i
    refine ⟨u i, mem i trivial, ?_⟩
    change (loc _ x).val _ = _
    rw [hx, eq]
    exact congrArg (algebraMap K ℂ) (by simpa [tuple] using RingHom.congr_fun he (X i))

open Filter

public theorem soluble {f : Pass J D} {t : σ → J.A} (h : Cover f t) :
    (atK f).Nonempty :=
  let ⟨x, hx, _⟩ := hits h _ Set.infinite_univ
  ⟨x, hx⟩

public theorem one {f : Pass J D} {t : Unit → J.A} (h : Cover f t) :
    ∀ᶠ ζ : K in cofinite, ∃ x ∈ atK f, J.loc x (t ()) = ζ := by
  apply mem_cofinite.2
  by_contra hn
  obtain ⟨x, hx, hh⟩ := hits h _ hn
  obtain ⟨ζ, bad, hz⟩ := hh ()
  exact bad ⟨x, hx, hz⟩

end Landfall

namespace GermConditions

/-! ### Details for reading the detectsFlagGerms_of_rigidity conditions -/

open Filter _root_.Topology

variable {e v : Type}

/-- The induced operator. -/
public theorem preserves_iff (π : (e → ℂ) →ₗ[ℂ] (v → ℂ)) (hπ : Surjective π)
    (d : Module.End ℂ (e → ℂ)) :
    (∀ a ∈ π.ker, d a ∈ π.ker) ↔
    ∃! g : Module.End ℂ (v → ℂ), ∀ a, π (d a) = g (π a) := by
  constructor
  · intro hd
    let u := π.ker.liftQ (π.comp d) (fun a => hd a)
    let g := u.comp ((π.quotKerEquivOfSurjective hπ).symm.toLinearMap)
    have he (a) : π (d a) = g (π a) := by simp [g, u]; rfl
    refine ⟨g, he, fun g' hg => LinearMap.ext fun b => ?_⟩
    obtain ⟨a, rfl⟩ := hπ b
    exact (hg a).symm.trans (he a)
  · rintro ⟨g, hg, -⟩ a ha
    exact (hg a).trans (by rw [LinearMap.mem_ker.mp ha, map_zero])

/-- Pulled-back fibers are constant near a marking in a fiber. -/
public theorem eventually_lift {H : Hall} (f : Pass J H) {a : H.Pt} {x : J.Mark}
    (hx : f.pt (J.loc x) = a) :
    ∀ᶠ y in 𝓝[{y | f.pt (J.loc y) = a}] x, f.lift y = f.lift x := by
  obtain ⟨s, os, xs, inj⟩ := H.covering.isLocalHomeomorph.isLocallyInjective (f.lift x)
  filter_upwards [f.lift.continuous.continuousWithinAt (os.mem_nhds xs),
    self_mem_nhdsWithin] with y ys hy
  exact inj ys xs (by rw [f.loc_lift, f.loc_lift, hx]; exact hy)

end GermConditions

end OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection
