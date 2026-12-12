module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PacketBatch
public import OAI.Analysis.Nash.Basic
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSheets
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FiniteLevelTransport
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula

/-!
# Galois return packets for algebraic comparison sheets

Return packets prescribe an action of the finite-level deck group at a
chosen approximation scale. The mass bound depends on the number of
distinct specified values of that action. Fine packets require uniform
exponential proximity of their centers and returned points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Matrix OAI.Analysis.Nash Schanuel.Places
open scoped Topology

variable {ι ν n : Type} [Fintype ι] [DecidableEq n] [Fintype n]

open FiniteLevelTransport (reduce two)

section

/-- A finite code for a subgroup action factoring through reduction. -/
structure FiniteActionCode (Γ : Subgroup (GL n ℤ_[2])) {L : Type} (f : GL n ℤ_[2] → L) (r : ℝ) : Prop where
  finite : (f '' (Γ : Set (GL n ℤ_[2]))).Finite
  card : ((f '' (Γ : Set (GL n ℤ_[2]))).ncard : ℝ) ≤ r
  stable : ∀ a ∈ Γ, ∀ b ∈ Γ, f a = f b → ∀ z ∈ Γ, f (z * a) = f (z * b)
  level : ∃ m : ℕ, ∀ a ∈ Γ, ∀ b ∈ Γ,
    reduce two m a = reduce two m b → f a = f b

/-- Return packets with prescribed finite-level deck action, up to code. -/
structure HasReturnPackets (s : ApproximationScale ℕ) (x : ι → ℂ) (aux : (ι → ℂ) → ν → ℂ)
    (Z : ℕ → Set (ι → ℂ)) (adicMatrix : (ι → ℂ) → (ℂ ≃+* ℂ) → GL n ℤ_[2])
    (Γ : ℕ → Subgroup (GL n ℤ_[2])) (η : ℝ) (fine : Prop) (b : ℕ → ι → ℂ) : Prop where
  give {good : Law → Prop} (h : Adjustable good)
      {L : ℕ → Type} (f : ∀ t, GL n ℤ_[2] → L t)
      (hc : ∀ᶠ t in s.u, FiniteActionCode (Γ t) (f t) ((s.k t : ℝ)^η))
      {J : Type} (g : ℕ → J → GL n ℤ_[2]) (hg : ∀ᶠ t in s.u, ∀ j, g t j ∈ Γ t) :
    ∃ B : PacketBatch s x aux η good J, B.b = b ∧ (fine → B.Fine) ∧
      ∀ᶠ t in s.u, ∀ j, ∀ σ ∈ B.packet t j,
        (σ ∘ B.b t) ∈ Z t ∧ adicMatrix (B.b t) σ.toRingEquiv ∈ Γ t ∧
        f t (adicMatrix (B.b t) σ.toRingEquiv) = f t (g t j)

end

namespace HasReturnPackets

variable {s : ApproximationScale ℕ} {x : ι → ℂ} {aux : (ι → ℂ) → ν → ℂ}
    {Z : ℕ → Set (ι → ℂ)} {adicMatrix : (ι → ℂ) → (ℂ ≃+* ℂ) → GL n ℤ_[2]}
    {Γ : ℕ → Subgroup (GL n ℤ_[2])} {η : ℝ} {fine : Prop} {b : ℕ → ι → ℂ}

private lemma finiteActionCode_reduce (Δ : Subgroup (GL n ℤ_[2])) (m : ℕ) {r : ℝ}
    (hm : ((2:ℝ)^m)^(Fintype.card n ^ 2) ≤ r) :
    FiniteActionCode Δ (reduce two m) r where
  finite := Set.toFinite _
  card := by
    have h : Nat.card (FiniteLevelTransport.FiniteQuotient n two m) ≤ (2 ^ m) ^ (Fintype.card n ^ 2) := by
      calc
        _ ≤ Nat.card (Matrix n n (ZMod (2 ^ m))) :=
          Nat.card_le_card_of_injective _ Units.val_injective
        _ = _ := by
          rw [Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
            Nat.card_eq_fintype_card, ← pow_mul, ← sq]
    apply le_trans _ hm
    exact_mod_cast (Set.ncard_le_card _).trans h
  stable := by
    intro a _ b _ h z _
    rw [map_mul, map_mul, h]
  level := ⟨m, fun _ _ _ _ => id⟩

public lemma project (h : HasReturnPackets s x aux Z adicMatrix Γ η fine b) {ν' : Type} (π : ν' → ν) :
    HasReturnPackets s x (fun y => aux y ∘ π) Z adicMatrix Γ η fine b := by
  constructor
  intro good hgood L f hc J g hg
  obtain ⟨B, hb, hf, hg⟩ := h.give hgood f hc g hg
  exact ⟨⟨B.b, B.μ, B.packet, B.ok, B.mass, B.small_b, fun i => B.small_aux (π i),
    B.commute.mono fun _ ht j σ hσ =>
      congrArg (fun f => f ∘ π) (ht j σ hσ), B.tends, B.returns⟩,
    hb, hf, hg⟩

public lemma level (h : HasReturnPackets s x aux Z adicMatrix Γ η fine b)
    {good : Law → Prop} (hg : Adjustable good) (m : ℕ → ℕ)
    (hm : ∀ᶠ t in s.u, ((2:ℝ)^(m t))^(Fintype.card n ^ 2) ≤ (s.k t : ℝ)^η)
    {J : Type} (g : ℕ → J → GL n ℤ_[2]) (hΓ : ∀ᶠ t in s.u, ∀ j, g t j ∈ Γ t) :
    ∃ B : PacketBatch s x aux η good J, B.b = b ∧ (fine → B.Fine) ∧
      ∀ᶠ t in s.u, ∀ j, ∀ σ ∈ B.packet t j,
        (σ ∘ B.b t) ∈ Z t ∧ adicMatrix (B.b t) σ.toRingEquiv ∈ Γ t ∧
        reduce two (m t) (adicMatrix (B.b t) σ.toRingEquiv) = reduce two (m t) (g t j) :=
  h.give hg (fun t => reduce two (m t)) (hm.mono fun _ h => finiteActionCode_reduce _ _ h) g hΓ

end HasReturnPackets

/-- Delivery theorem, using an algebraic comparison approximation and an étale comparison family.

Along the main scales: fine packets for fast convergence applications.
Along any slower or faster scale (provided H is still subpower):
coarse packets for a finer orbit argument.
-/
public class ComparisonReturnPackets : Prop where
  fine {ι ν n : Type} [Fintype ι] [Fintype ν] [DecidableEq n] [Fintype n]
      {U : Set (ι → ℂ)} {x : ι → ℂ} (A : ComparisonApproximation x) (D : FiniteLevelTransport U n) (hU : U ∈ 𝓝 x)
      (aux : (ι → ℂ) → ν → ℂ) (h : NashAt x aux) :
    HasReturnPackets A.scale x aux A.fine (D.adicMatrix two)
      (fun t => D.levelFourImage (A.center t) (aux (A.center t))) (A.ξ / 4) True A.center
  coarse {ι ν n : Type} [Fintype ι] [Fintype ν] [DecidableEq n] [Fintype n]
      {U : Set (ι → ℂ)} {x : ι → ℂ} (A : ComparisonApproximation x) (D : FiniteLevelTransport U n) (hU : U ∈ 𝓝 x)
      (aux : (ι → ℂ) → ν → ℂ) (h : NashAt x aux)
      (s : ApproximationScale ℕ) (hu : s.u = A.scale.u) (hs : s.Subpower (fun t => (A.H t : ℝ))) :
    HasReturnPackets s x aux A.Z (D.adicMatrix two)
      (fun t => D.levelFourImage (A.center t) (aux (A.center t))) (1/4) False A.center

end OAI.NumberTheory.Transcendence.IteratedPeriods
