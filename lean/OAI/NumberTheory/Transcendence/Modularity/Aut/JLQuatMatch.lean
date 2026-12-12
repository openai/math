module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLInterior
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatDefinite


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

/-- Auxiliary endpoint for detecting characters. -/
def Dq.NrdSurjective : Prop := ∀ q, Function.Surjective (Dq.nrd q)

namespace JL

/-- `x` represents a slot if conjugation puts `γ` in the desired coset. -/
def InSlot {G : Type*} [Group G] (γ g : G) (K : Subgroup G) (x : G) : Prop :=
  g⁻¹ * (x⁻¹ * γ * x) ∈ K

variable {q : Nat.Primes}

/-- Existence of a correspondence of slots modulo right K vs right H,
compatible with left action of corresponding elements of the two
generated fields. -/
def LinkedSlots (γ g : GLq q) (K : Subgroup (GLq q))
    (δ d : Dq q) (H : Subgroup (Dq q)) : Prop :=
  ∃ r : GLq q → Dq q → Prop,
    (∀ x, InSlot γ g K x ↔ ∃ y, r x y) ∧
    (∀ y, InSlot δ d H y ↔ ∃ x, r x y) ∧
    ∀ (x y x' y'), r x y → r x' y' →
    ∀ (a b : ℚ_[q]) (t : GLq q) (u : Dq q),
      t.val = a • 1 + b • γ.val → u.val = a • 1 + b • δ.val →
      (x⁻¹ * t * x' ∈ K ↔ y⁻¹ * u * y' ∈ H)

/-- Match between `gK` and `dH` at q. -/
structure Match (g : GLq q) (K : Subgroup (GLq q)) (d : Dq q) (H : Subgroup (Dq q)) :
    Prop where
  co_K : K.IsCO
  co_H : H.IsCO
  le_K : K ≤ GLq.K q
  normal_K : g ∈ Subgroup.normalizer (K : Set (GLq q))
  normal_H : d ∈ Subgroup.normalizer (H : Set (Dq q))
  elliptic (x) : x ∈ K → ∀ y, y * (g*x) * y⁻¹ ∉ GLq.B q
  det : g.det = Dq.nrd q d
  regular_K (x) : x ∈ K →
    ¬ IsSquare ((g*x).val.trace ^ 2 - 4*(g*x).val.det)
  regular_H (x) : x ∈ H →
    ¬ IsSquare ((QA.trd (d*x).val)^2 - 4*QA.nrd (d*x).val)
  slots (γ : GLq q) (δ : Dq q) :
    γ.val.trace = QA.trd δ.val → γ.val.det = QA.nrd δ.val →
    LinkedSlots γ g K δ d H

namespace Match

/-- Matches for arbitrarily deep ball subgroups at each noncentral d. -/
def Rich : Prop :=
  ∀ {q : Nat.Primes} {d : Dq q}, d ∉ Subgroup.center (Dq q) →
    ∀ K₀ : Subgroup (GLq q), K₀.IsCO →
    ∀ n₀ : ℕ, ∃ n ≥ n₀, ∃ g K, K ≤ K₀ ∧ Match g K d (Dq.filtration q n)

variable {S : Finset Nat.Primes}

abbrev levG (L : Subgroup (GLAd.Away S)) (K : (q : S) → Subgroup (GLq q)) :
    Subgroup GLAd :=
  (L.prod (Subgroup.pi Set.univ K)).comap (GLAd.splitAway S).toMulEquiv.toMonoidHom

abbrev levD (L : Subgroup (GLAd.Away S)) (H : (q : S) → Subgroup (Dq q)) :
    Subgroup (DAd S) :=
  L.prod (Subgroup.pi Set.univ H)

/-- Fixed points correspond with a factor of two. -/
def Global : Prop :=
  ∀ {S : Finset Nat.Primes}, S.Nonempty →
  ∀ (D : Definite S)
    (a : GLAd.Away S) (L L' : Subgroup (GLAd.Away S)),
    L' ≤ L → (∀ x ∈ L', a⁻¹ * x * a ∈ L) →
  ∀ (g : (q : S) → GLq q) (K : (q : S) → Subgroup (GLq q))
    (d : DR S) (H : (q : S) → Subgroup (Dq q)),
    (∀ q, Match (g q) (K q) (d q) (H q)) →
    Neat Y (levG L K) →
    Neat (Z D.Γ) (levD L H) →
    Nonempty (
      Fix Y (levG L' K) ((GLAd.splitAway S).symm (a,g)) (levG L K) ≃
      Bool × Fix (Z D.Γ) (levD L' H) (a,d) (levD L H))

end Match

end JL
end OAI.NumberTheory.Transcendence.Modularity
