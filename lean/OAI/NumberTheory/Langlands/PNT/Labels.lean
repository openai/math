module

public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict

/-!
Labels at finite places of `L`, recording arithmetic Frobenius in `K`.
`OverLabels f s A l` permits omitting places above a set `s` of rational
primes or primes ramified *in K*. `A` is the set of active places.

`pointWeight A l g` and `testWeight A l φ` use the usual local-degree
place weight.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.PNT

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [IsGalois ℚ K]

/-- Agreement on places above unramified primes outside `s`. -/
def OverLabels (f : K →+* L) (s : Finset Nat.Primes)
    (A : Set (FinPlace L)) (l : FinPlace L → Gal(K/ℚ)) : Prop :=
  ∀ v : FinPlace L, v.p ∉ s → (FinPlace.ratEquiv.symm v.p).Unram K →
    v ∈ A ∧ l v = (v.restrict f).arFrob ℚ

lemma OverLabels.self (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    OverLabels (RingHom.id K) ∅ Set.univ (fun v => v.arFrob ℚ) :=
  fun _ _ _ => ⟨Set.mem_univ _, rfl⟩

lemma OverLabels.restrict (f : K →+* L) :
    OverLabels f ∅ Set.univ (fun v => (v.restrict f).arFrob ℚ) :=
  fun _ _ _ => ⟨Set.mem_univ _, rfl⟩

/-- Restricting the chosen Frobenius at v works just as well. -/
lemma OverLabels.project [IsGalois ℚ L] (f : K →+* L) (r : Gal(L/ℚ) → Gal(K/ℚ))
    (he : ∀ g x, f (r g x) = g (f x)) :
    OverLabels f ∅ Set.univ (fun v => r (v.arFrob ℚ)) := by
  intro v _ hu
  refine ⟨Set.mem_univ _, ?_⟩
  have hr := hu (v.restrict f) (by rw [FinPlace.restrict_rat, FinPlace.p_restrict])
  exact FinPlace.eq_arFrob_restrict f (Subsingleton.elim ..) rfl hr
    (fun x => (he (v.arFrob ℚ) x).symm)

variable {f : K →+* L} {l : FinPlace L → Gal(K/ℚ)}

lemma OverLabels.excluding (h : OverLabels f ∅ Set.univ l) (s : Finset Nat.Primes) :
    OverLabels f s {v | v.p ∉ s} l :=
  fun v hv hu => ⟨hv, (h v (Finset.notMem_empty _) hu).2⟩

variable {s : Finset Nat.Primes} {A : Set (FinPlace L)}

lemma OverLabels.unram (h : OverLabels f s A l) :
    OverLabels f s {v | v ∈ A ∧ (FinPlace.ratEquiv.symm v.p).Unram K} l :=
  fun v hv hu => ⟨⟨(h v hv hu).1, hu⟩, (h v hv hu).2⟩

section
variable {G : Type} (A : Set (FinPlace L)) (l : FinPlace L → G)

open Classical in
/-- Weight testing one label. -/
def pointWeight (g : G) (v : FinPlace L) : ℝ :=
  if v ∈ A ∧ l v = g then v.toPlace.weight else 0

open Classical in
/-- Weight testing a function on labels. -/
def testWeight {E : Type} [Zero E] [SMul ℝ E] (φ : G → E) (v : FinPlace L) : E :=
  if v ∈ A then v.toPlace.weight • φ (l v) else 0

lemma pointWeight_nonneg (g : G) (v : FinPlace L) : 0 ≤ pointWeight A l g v := by
  unfold pointWeight
  split
  · exact v.toPlace.weight_pos.le
  · exact le_rfl

lemma pointWeight_le (g : G) (v : FinPlace L) :
    pointWeight A l g v ≤ v.toPlace.weight := by
  unfold pointWeight
  split
  · exact le_rfl
  · exact v.toPlace.weight_pos.le

lemma testWeight_eq [Fintype G] {E : Type} [AddCommMonoid E] [Module ℝ E]
    (φ : G → E) (v : FinPlace L) :
    testWeight A l φ v = ∑ g, pointWeight A l g v • φ g := by
  classical
  by_cases hv : v ∈ A <;> simp [testWeight, pointWeight, hv, ite_smul]

end
end OAI.NumberTheory.Langlands.PNT
