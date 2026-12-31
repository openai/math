module

public import OAI.NumberTheory.Langlands.Tilt

/-!
# Perfectoid Banach algebras
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

/-- A spectral Banach algebra over `ℚ_[p]` is perfectoid in our sense
if Frobenius is onto on the ring of integers modulo `p`, and
there is a scaled unit of norm `1/p` in the tilt.
We work with algebras over a perfectoid field, where the latter
condition can always be supplied from the base. -/
class Perfectoid (p : ℕ) [Fact p.Prime]
    (A : Type*) [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A] : Prop where
  approx (x : A) : ‖x‖ ≤ 1 → ∃ y : A, ‖y ^ p - x‖ ≤ (p : ℝ)⁻¹
  deep : ∃ t : (Tilt p A)ˣ, ‖(t : Tilt p A)‖ = (p : ℝ)⁻¹ ∧ ‖((t⁻¹ : _) : Tilt p A)‖ = p

namespace Tilt

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ_[p] B]
  [IsUltrametricDist B] [NormOneClass B] [NormPowClass B] [CompleteSpace B]
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

instance [Perfectoid p K] : NontriviallyNormedField (Tilt p K) where
  non_trivial := by
    obtain ⟨t, _, ht⟩ := Perfectoid.deep (p := p) (A := K)
    exact ⟨↑(t⁻¹), ht.symm ▸ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)⟩

variable (p)

/-- Functoriality for continuous ring homomorphisms. -/
def map (f : A →+* B) (hf : Continuous f) : Tilt p A →+* Tilt p B :=
  let g (x : Tilt p A) : Tilt p B :=
    ⟨fun n => f (x.val n), fun n => by rw [← map_pow, val_pow_p]⟩
  { toFun := g
    map_zero' := by ext; simp [g]
    map_one' := by ext; simp [g]
    map_mul' := fun x y => by ext; simp [g]
    map_add' := fun x y => by
      ext n
      refine tendsto_nhds_unique ?_ (tendsto_pow_add (g x) (g y) n)
      simpa only [g, Function.comp_def, map_pow, map_add] using
        (hf.tendsto _).comp (tendsto_pow_add x y n) }

@[simp] lemma val_map (f : A →+* B) (hf : Continuous f) (x : Tilt p A) (n : ℕ) :
    (map p f hf x).val n = f (x.val n) := rfl

@[simp] lemma sharp_map (f : A →+* B) (hf : Continuous f) (x : Tilt p A) :
    (map p f hf x).sharp = f x.sharp := rfl

@[fun_prop]
lemma continuous_map (f : A →+* B) (hf : Continuous f) : Continuous (map p f hf) := by
  refine isEmbedding_val.isInducing.continuous_iff.mpr ?_
  exact continuous_pi <| fun i => hf.comp (continuous_val i)

variable {p} [NormedAlgebra K A]

instance (priority := low) : Algebra (Tilt p K) (Tilt p A) :=
  (map p (algebraMap K A) (continuous_algebraMap _ _)).toAlgebra

@[simp] lemma val_algebraMap (x : Tilt p K) (n : ℕ) :
    (algebraMap _ (Tilt p A) x).val n = algebraMap K A (x.val n) := rfl

@[simp] lemma sharp_algebraMap (x : Tilt p K) :
    (algebraMap _ (Tilt p A) x).sharp = algebraMap K A x.sharp := rfl

instance (priority := low) : NormedAlgebra (Tilt p K) (Tilt p A) where
  norm_smul_le x y := by
    rw [Algebra.smul_def]
    refine (norm_mul_le _ _).trans ?_
    rw [← norm_sharp (algebraMap _ (Tilt p A) x), sharp_algebraMap,
      norm_algebraMap, norm_one, mul_one, norm_sharp]

end Tilt

end OAI.NumberTheory.Langlands
