module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Choosing general coefficients

A filter corresponding to nonempty Zariski open conditions on affine space.
A general linear combination avoids vanishing if at least one coefficient
is nonvanishing there.
-/

@[expose] public section
noncomputable section

open CategoryTheory MvPolynomial Filter

namespace AlgebraicGeometry

variable {ι K : Type} [Field K]

/-- Filter on tuples of field elements given by nonempty open conditions
(as opens in affine space). Proper over an infinite field. -/
def generalCoefficients (ι K : Type) [Field K] : Filter (ι → K) where
  sets := {s | ∃ p : MvPolynomial ι K, p ≠ 0 ∧ ∀ c, eval c p ≠ 0 → c ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨p, hp, h⟩ e => ⟨p, hp, fun c hc => e (h c hc)⟩
  inter_sets := fun ⟨p, hp, h⟩ ⟨q, hq, k⟩ =>
    ⟨p*q, mul_ne_zero hp hq, fun c hc => by
      rw [map_mul, mul_ne_zero_iff] at hc
      exact ⟨h c hc.1, k c hc.2⟩⟩

theorem eventually_generalCoefficients {P : (ι → K) → Prop} :
    (∀ᶠ c in generalCoefficients ι K, P c) ↔
      ∃ p : MvPolynomial ι K, p ≠ 0 ∧ ∀ c, eval c p ≠ 0 → P c :=
  Iff.rfl

instance [Infinite K] : (generalCoefficients ι K).NeBot := by
  constructor
  intro h
  obtain ⟨p, hp, he⟩ : ∀ᶠ _ in generalCoefficients ι K, False := by simp [h]
  exact hp (MvPolynomial.funext fun c => by rw [map_zero]; exact not_ne_iff.mp (he c))

theorem eventually_eval_ne_zero {p : MvPolynomial ι K} (hp : p ≠ 0) :
    ∀ᶠ c in generalCoefficients ι K, eval c p ≠ 0 :=
  ⟨p, hp, fun _ => id⟩

theorem eventually_sum_ne_zero [Fintype ι] (K : Type) [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (b : V) {s : ι → V} (hs : ∃ i, s i ≠ 0) :
    ∀ᶠ c in generalCoefficients ι K, b + ∑ i, c i • s i ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hs
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hi
  let p : MvPolynomial ι K := C (l b) + ∑ i, X i * C (l (s i))
  have e (c) : eval c p = l (b + ∑ i, c i • s i) := by simp [p]
  refine ⟨p, ?_, fun c hc hn => hc (by rw [e, hn, map_zero])⟩
  intro h
  have e₀ : l b = 0 := by simpa [h] using (e 0).symm
  exact hl (by simpa [h, e₀, ite_smul] using (e (fun j => if j=i then 1 else 0)).symm)

theorem Scheme.Hom.eventually_isUnit_sum {X : Scheme.{0}} (f : X ⟶ Sp K) [Fintype ι]
    (b : X.Raw) {s : ι → X.Raw} {x : X} (hs : ∃ i, IsUnit (s i x)) :
    ∀ᶠ c in generalCoefficients ι K, IsUnit ((b + ∑ i, f.spCoord (c i) * s i) x) := by
  obtain ⟨i, hi⟩ := hs
  let k := IsLocalRing.ResidueField (X.Os x)
  let r : X.Os x →+* k := IsLocalRing.residue _
  let a := r.comp ((Pi.evalRingHom _ x).comp f.spCoord)
  let : Algebra K k := a.toAlgebra
  filter_upwards [eventually_sum_ne_zero K (r (b x)) (s := fun i => r (s i x))
    ⟨i, (hi.map r).ne_zero⟩] with c hc
  rw [← isUnit_map_iff r, isUnit_iff_ne_zero]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, map_add, map_sum, map_mul]
  exact hc

/-- A tuple of general coefficients maps into every nonempty open
(equivalently converges to every point). -/
theorem tendsto_eval_support (x : Sp (MvPolynomial ι K)) :
    Tendsto (fun c => (Sp.pt (eval c)).support) (generalCoefficients ι K) (nhds x) := by
  intro U hU
  obtain ⟨_, ⟨p, rfl⟩, hx, hp⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hU
  refine ⟨p, fun e => (PrimeSpectrum.mem_basicOpen p x).mp hx (e.symm ▸ Ideal.zero_mem _),
    fun c hc => hp ((PrimeSpectrum.mem_basicOpen p _).mpr ?_)⟩
  exact fun h => h (isUnit_iff_ne_zero.mpr hc)

end AlgebraicGeometry
