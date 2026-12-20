module

public import OAI.NumberTheory.ShaAV.Projectivize.Panels
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Families with values in a rational function field

A criterion for `Moving`: near any given base point we can express the
coordinates as quotients with regular polynomial data and nonzero
denominators in the fiber.
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable {σ F J : Type} [Field F] [Algebra ℂ F]
  (B : Chart G) (φ : MvPolynomial σ ℂ →ₐ[ℂ] F)

/-- Polynomial families near x. -/
def localPoly (x : G) : Subring (G → F) where
  carrier := {f | ∃ p, ∀ᶠ y in 𝓝 x, ∃ q, B.SpPoly y p q ∧ φ q = f y}
  zero_mem' := ⟨_, .of_forall fun _ => ⟨0, .base 0, map_zero φ⟩⟩
  one_mem' := ⟨_, .of_forall fun _ => ⟨1, .base 1, map_one φ⟩⟩
  add_mem' := by
    rintro f g ⟨p, hf⟩ ⟨p', hg⟩
    refine ⟨p+p', ?_⟩
    filter_upwards [hf, hg] with y hf hg
    obtain ⟨q, h, e⟩ := hf
    obtain ⟨q', h', e'⟩ := hg
    exact ⟨_, h.add h', by rw [map_add, e, e']; rfl⟩
  neg_mem' := by
    rintro f ⟨p, hf⟩
    refine ⟨-p, ?_⟩
    filter_upwards [hf] with y hf
    obtain ⟨q, h, e⟩ := hf
    refine ⟨-q, fun n => ?_, by rw [map_neg, e]; rfl⟩
    rw [coeff_neg, coeff_neg]
    exact (h n).neg
  mul_mem' := by
    rintro f g ⟨p, hf⟩ ⟨p', hg⟩
    refine ⟨p*p', ?_⟩
    filter_upwards [hf, hg] with y hf hg
    obtain ⟨q, h, e⟩ := hf
    obtain ⟨q', h', e'⟩ := hg
    exact ⟨_, h.mul h', by rw [map_mul, e, e']; rfl⟩

/-- Local fractions in polynomial families. -/
abbrev LocalRat (x : G) : (G → F) → Prop :=
  FracAt (B.localPoly φ x).subtype x (𝓝 x)

lemma localRat_reg {x : G} {f : G → ℂ} (hf : B.Reg x f) :
    B.LocalRat φ x (fun y => algebraMap ℂ F (f y)) := by
  refine FracAt.base (φ := (B.localPoly φ x).subtype) ⟨_, C (B.germ f), ?_⟩
  filter_upwards [hf.eventually] with y hy
  exact ⟨C (f y), .const hy.sp, φ.commutes _⟩

lemma localRat_const (h : ∀ a, ∃ p q, φ q ≠ 0 ∧ φ q * a = φ p) (x : G) (a : F) :
    B.LocalRat φ x (fun _ => a) := by
  obtain ⟨p, q, hq, e⟩ := h a
  let u (r) : B.localPoly φ x :=
    ⟨fun _ => φ r, _, .of_forall fun _ => ⟨r, .base r, rfl⟩⟩
  exact ⟨u p, u q, hq, .of_forall fun _ => e⟩

lemma moving_of_localRat [Finite J] (hinj : Function.Injective φ)
    (s : G → J → F) (hne : ∀ x, s x ≠ 0)
    (hs : ∀ x j, B.LocalRat φ x (fun y => s y j)) :
    B.Moving (fun x p => Cross (s x) (φ ∘ p)) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro x p q hp hq i j
    apply hinj
    rw [map_mul, map_mul]
    exact hp.symm.trans hq (hne x) i j
  · intro x p q hp hn h
    refine hp.trans (w := φ ∘ q) ?_ ?_
    · intro i j
      exact (map_mul φ _ _).symm.trans ((congrArg φ (h i j)).trans (map_mul φ _ _))
    · intro e
      apply hn
      funext i
      exact hinj ((congrFun e i).trans (map_zero φ).symm)
  · obtain ⟨P, Q, hQ, h⟩ := FracAt.clear (hs x)
    choose p hp using fun j => (P j).property
    have hsol : ∀ᶠ y in 𝓝 x, ∃ q, Cross (s y) (φ ∘ q) ∧
        (Q.val y ≠ 0 → q ≠ 0) ∧ ∀ j, B.SpPoly y (p j) (q j) := by
      filter_upwards [eventually_all.mpr hp, h] with y hy h
      choose q hq eq using hy
      have e (j) : φ (q j) = s y j * Q.val y :=
        (eq j).trans (((h j).symm).trans (mul_comm ..))
      refine ⟨q, .of_mul _ e, fun hn he => ?_, hq⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hne y)
      exact mul_ne_zero hj hn ((e j).symm.trans (by rw [he, Pi.zero_apply, map_zero]))
    obtain ⟨q, hq, hn, he⟩ := hsol.self_of_nhds
    refine ⟨p, ?_, q, hq, hn hQ, he⟩
    filter_upwards [B.gen hsol] with y hy
    obtain ⟨r, hr, -, he⟩ := hy
    exact ⟨r, hr, he⟩

end SAV.Projectivize.Chart
