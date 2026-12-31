module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-!
# Compact-range cofinality, one string per slot

Given bijective projection of the paired-string relation in each
slot to one chosen side, here is the cofinality for the corresponding
single-string pose ranges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

theorem pair_bounded {q : l.Quake} (x : q.Pair) (a b : Bool) (r : ℤ) :
    (x.string a).Bounded r ↔ (x.string b).Bounded r := by
  have eq := x.compat.2 0 0 (by simp)
  have iff : (x.string false).Bounded r ↔ (x.string true).Bounded r := by
    erw [Tags.String.bounded_iff_zero, Tags.String.bounded_iff_zero, eq]
  cases a <;> cases b
  · rfl
  · exact iff
  · exact iff.symm
  · rfl

/-- The tier bound n covers poses viewing one side per slot, with arbitrary
strings bounded on reduction by r, labels in K, arbitrary offsets.
To get the Allows condition used in the tests choose offsets also lying
in the cube there. No other restrictions. -/
def Covers (n : ℕ) (r : ℤ) (K : Set (AutoSpace S.n F))
    (v : Venue l y) (Z : Finset ℕ) : Prop :=
  ∀ (s : Z → Bool) (x : ∀ z : Z, (v.quake z).Site (s z)),
    (∀ z, (x z).string.Bounded r) → (∀ z, (x z).label ∈ K) →
    ∀ offset, ∃! P : v.Pose Z, P.Tier n ∧ P.offset = offset ∧
      ∀ z, (P.pair z).site (s z) = x z

def CompletePairing (v : Venue l y) (Z : Finset ℕ) : Prop :=
  ∀ (z : Z) (s : Bool), Function.Bijective (fun x : (v.quake z).Pair => x.site s)

theorem covers (r : ℤ) {K : Set (AutoSpace S.n F)} (hK : IsCompact K) :
    ∃ n : ℕ, ∀ (v : Venue l y) (Z), CompletePairing v Z → Covers n r K v Z := by
  obtain ⟨m, h⟩ := S.levels.exists_superset_of_isCompact hK
  refine ⟨max m r.toNat, ?_⟩
  intro v Z hc s x hx hx' f
  choose g hg using fun z => (hc z (s z)).surjective (x z)
  let P : v.Pose Z := ⟨g, f⟩
  refine ⟨P, ⟨?_, rfl, hg⟩, ?_⟩
  · intro z
    have hr := hx z
    have hk := hx' z
    rw [← hg z] at hr hk
    exact ⟨S.levels.subset (le_max_left ..) (h hk),
      fun b => ((pair_bounded (g z) (s z) b r).mp hr).weaken (by omega)⟩
  · rintro Q ⟨-, hf, he⟩
    exact Venue.Pose.ext (funext fun z =>
      (hc z (s z)).injective ((he z).trans (hg z).symm)) hf

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
