module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.InterpolationLiteral
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Traces
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia

/-!
Example: interpolation need not give a character (Paper 8 §1.2).
Criterion applied to abstract integral data, **not**
claiming such an example with data coming from the cuspidal setting.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four

open _root_.Filter Inverse integers

variable (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "K" => ℚ_[ℓ]
local notation "Kbar" => AlgClosure K
local notation "O" => integers K

/-- Reduction data at precision k (length bound as in the manuscript). -/
def Level (p : AbsGal F →* Klein) (S : Set (FinPlace F))
    (t : FinPlace F → ℕ → O) (k : ℕ) : Prop :=
  ∃ c : Klein → ResRing K k, (∀ x y, c (x * y) = c (y * x)) ∧
    (∀ v ∈ S, ∀ m : ℕ, 0 < m → c (p v.aFrob ^ m) = reduce K k (t v m)) ∧
    Module.length O ((Submodule.span (ResRing K k)
      (Set.range fun y x => c (x * y))).restrictScalars O) ≤ ((k * 2 ^ 2 : ℕ) : ℕ∞)

/--
The abstract interpolation criterion holds for some data for n = 2 and
L₀ = L the ℓ-adics, with result not a character. Even the same four-group
quotient works at every precision; we realize exactly the manuscript example.
-/
def Obstruction : Prop :=
  ∃ (S : Set (FinPlace F)) (t : FinPlace F → ℕ → O) (p : AbsGal F →* Klein),
    S ∈ cofinite ∧ Continuous p ∧ Function.Surjective p ∧
    (∀ v ∈ S, ∀ g ∈ AbsGal.inertia v.Comp, p (v.loc.galMap g) = 1) ∧
    (∀ k, Level F ℓ p S t k) ∧
    (∀ k, Approx S t (.id _) (2 ^ 2) k) ∧
    ∃ f, Interpolated S t (2 ^ 2) f ∧
      (∃ g : AbsGal F ⧸ kernel S → O, Continuous g ∧ ∀ x, f x = g x) ∧
      (fun x => algebraMap K Kbar (f x : K)) = twice Kbar ∘ p ∧
      Fractional Kbar p ∧
      ∀ X : FRep Kbar (AbsGal F), X.char ≠ fun x => algebraMap K Kbar (f x : K)

private theorem length_bound (k : ℕ) (T : Submodule O (Klein → ResRing K k)) :
    Module.length O T ≤ ((k * 2 ^ 2 : ℕ) : ℕ∞) := by
  have e : Module.length O (ResRing K k) = k :=
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O k
  apply (Module.length_le_of_injective T.subtype T.subtype_injective).trans
  rw [Module.length_pi_of_fintype, Finset.sum_const, e, Finset.card_univ, card,
    nsmul_eq_mul, mul_comm]
  norm_num

theorem of_density [PNT.FrobeniusDensity] : Obstruction F ℓ := by
  obtain ⟨p, pc, ps, -, frac⟩ := reverse_four F ℓ
  let S := {v : FinPlace F | ∀ g ∈ AbsGal.inertia v.Comp, p (v.loc.galMap g) = 1}
  have co : S ∈ cofinite := FinPlace.eventually_inertia
    ⟨p.ker, show IsOpen (p ⁻¹' {1}) from (isOpen_discrete _).preimage pc⟩

  let b (g : Klein) : O := if g = 1 then 2 else 0
  let f := b ∘ p
  let t := fun (v : FinPlace F) (m : ℕ) => f (v.aFrob ^ m)

  have lv (k : ℕ) : Level F ℓ p S t k := by
    refine ⟨fun g => reduce K k (b g), fun x y => by rw [mul_comm],
      ?_, length_bound ℓ k _⟩
    intro v _ m _
    exact congrArg (reduce K k ∘ b) (map_pow p v.aFrob m).symm
  have ap (k : ℕ) : Approx S t (.id _) (2 ^ 2) k := by
    obtain ⟨c, z, r, l⟩ := lv k
    exact approx_of_quotient t _ _ _ p ps ((IsLocallyConstant.iff_continuous _).mpr pc)
      (fun _ h => h) c z r l

  have fc : Continuous f := continuous_of_discreteTopology.comp pc
  have fit : Fits S t f := by
    refine ⟨?_, ?_, fun _ _ _ _ => rfl⟩
    · intro x y
      change b (p _) = b (p _)
      rw [map_mul, map_mul, mul_comm]
    · intro v h x g hg
      change b (p _) = b (p _)
      rw [map_mul, h g hg, mul_one]

  obtain ⟨g, hg⟩ := reverse_limit t (.id _) (2 ^ 2) (degreeOne_le_cofinite co)
    Function.injective_id continuous_id (Eventually.of_forall ap).frequently
  obtain rfl := hg.unique f fc fit

  have e : (fun x => algebraMap K Kbar (f x : K)) = twice Kbar ∘ p := by
    funext x
    change ((algebraMap K Kbar).comp (O).subtype) (b (p x)) = twice Kbar (p x)
    simp only [b, twice]
    split
    · rw [map_ofNat]
    · rw [map_zero]
  refine ⟨S, t, p, co, pc, ps, fun _ h => h, lv, ap, f, hg,
    (factors fc fit.central).mpr fit.inertia, e, frac, ?_⟩
  rw [e]
  exact frac.not_char

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four
