module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Groups Matrix MumfordTate

variable {K L : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

namespace Groups

/-- σ maps K onto L. -/
def ConjugateField (σ : GalC) (K L : IntermediateField ℚ ℂ) : Prop :=
  ∀ x, x ∈ K ↔ σ x ∈ L

lemma conjugateField_map (σ : GalC) (K : IntermediateField ℚ ℂ) :
    ConjugateField σ K (K.map (galCEqv σ).toAlgHom) := by
  intro x
  rw [IntermediateField.mem_map]
  refine ⟨fun hx => ⟨_, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, he⟩
  rwa [← σ.injective he]

lemma exists_conjugateField (σ : GalC) (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ ConjugateField σ K L := by
  exact ⟨_, inferInstance, conjugateField_map σ K⟩

namespace RSys

/-- Absolute transport between conjugate systems with matched de Rham frames. -/
structure Absolute (σ : GalC) (X : Sys K n) (Y : Sys L n)
    (c : Nat.Primes → GL n ℂ) : Prop where
  transport : Transport σ X Y c (X.mt RI.hod) (Y.mt RI.hod)
  adic (ℓ : Nat.Primes) : ∃ g : GL n ℚ_[ℓ], GeneralLinearGroup.map (Arith.Local.stdEmb ℓ) g = c ℓ
  intertwine (ℓ) {τ τ'} :
    galCRes σ * τ.val = τ'.val * galCRes σ →
    c ℓ * X.rho ℓ τ = Y.rho ℓ τ' * c ℓ
  vector {M N} : X.HasMHS RI.hod M → Y.HasMHS RI.hod N →
    ∀ v, M.IsHodge v → ∃ w, N.IsHodge w ∧
      twist σ (X.P.val *ᵥ v) = Y.P.val *ᵥ w ∧
      ∀ ℓ, (c ℓ).val *ᵥ v = w
  subspace {M N} : X.HasMHS RI.hod M → Y.HasMHS RI.hod N →
    ∀ U, M.IsSub U → ∃ V, N.IsSub V ∧
      twist σ '' (X.dRSub U) = (Y.dRSub V : Set (n → ℂ)) ∧
      ∀ ℓ, U.map (c ℓ).val.mulVecLin = V

end RSys
end Groups

namespace MumfordTate

/-- Absoluteness conclusions for σ mapping K to L.

Note `hom` also handles independence of presentation. Applied to
an identity on X, it identifies any two conjugates by an isomorphism
(identity in de Rham coordinates), preserving the transports. And
applied to a subobject or quotient presentation, together with
`exists_conjugate`, it gives a conjugate presentation, with
`RSys.MatchedHom` (and injectivity/surjectivity immediate because of
compatibility on de Rham coordinates or with even a single transport). -/
structure Absoluteness (geo : GeoPred) (σ : GalC)
    (K L : IntermediateField ℚ ℂ) [NumberField K] [NumberField L] : Prop where
  tensorClosed :
    (SysConjugate (K := K) (L := L) geo σ).TensorClosed
  exists_conjugate {a : Type} [DecidableEq a] [Fintype a]
    {X : Sys K a} (hX : geo K X) : ∃ Y : Sys L a, ∃ c, SysConjugate geo σ X Y c
  spec {a : Type} [DecidableEq a] [Fintype a]
    {X : Sys K a} {Y : Sys L a} {c} :
    SysConjugate geo σ X Y c → geo K X ∧ geo L Y ∧ X.Absolute σ Y c
  hom {a b : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    {X : Sys K a} {Y : Sys L a} {c}
    {X' : Sys K b} {Y' : Sys L b} {c'} :
    SysConjugate geo σ X Y c → SysConjugate geo σ X' Y' c' →
    ∀ f, X.IsHom X' f → ∃ g, RSys.MatchedHom σ X Y c X' Y' c' f g

/-- Absoluteness under every change of complex embedding. -/
def AbsolutenessAll (geo : GeoPred) : Prop :=
  ∀ {σ} {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L],
    ConjugateField σ K L → Absoluteness geo σ K L

end MumfordTate
end OAI.NumberTheory.Transcendence
