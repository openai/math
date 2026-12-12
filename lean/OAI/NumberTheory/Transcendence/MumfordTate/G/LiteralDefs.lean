module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.AbsoluteDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.AdequacyDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Cr

/-!
# G vector, subspace and morphism conclusions on native coefficients

Supplement to the comparison theorem. In contrast to testing these
conclusions on complexifications, we state them here literally on
rational vectors, rational subspaces, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Matrix Groups Groups.RSys Arith.Local Deep

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

/-- Simultaneous invariant. -/
structure LiteralInvariant (X : Sys K n) (M : MHS n) (v : n → ℚ) : Prop where
  hodge : M.IsHodge (vecMap (algebraMap ℚ ℂ) v)
  fixed (ℓ : Nat.Primes) (σ) :
    let v' := vecMap (algebraMap ℚ ℚ_[ℓ]) v
    (X.rhoAdic ℓ σ).val *ᵥ v' = v'
  periods : ∃ w : n → K,
    X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) v = vecMap (algebraMap K ℂ) w ∧
    ∀ (p : Nat.Primes) (ι),
      (X.ppD p ι).val *ᵥ vecMap (algebraMap ℚ (BD p)) v = vecMap (toBD K ι) w

structure LiteralTests (X : Sys K n) (M : MHS n) : Prop where
  hodge_iff (v : n → ℚ) :
    M.IsHodge (vecMap (algebraMap ℚ ℂ) v) ↔
    ∃ w, X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) v = vecMap (algebraMap qbar ℂ) w
  vector_orbit (v : n → ℚ) (ℓ : Nat.Primes) :
    M.IsHodge (vecMap (algebraMap ℚ ℂ) v) ↔
    (Set.range fun σ =>
      (X.rhoAdic ℓ σ).val *ᵥ vecMap (algebraMap ℚ ℚ_[ℓ]) v).Finite
  invariant (v : n → ℚ)
      (hv : ∀ g ∈ X.group, g.val *ᵥ vecMap (algebraMap ℚ ℂ) v =
        vecMap (algebraMap ℚ ℂ) v) :
    LiteralInvariant X M v
  sub_iff (B : Submodule ℚ (n → ℚ)) :
    M.IsSub (vecSpan (algebraMap ℚ ℂ) B) ↔
    ∃ D, X.dRSub (vecSpan (algebraMap ℚ ℂ) B) = vecSpan (algebraMap qbar ℂ) D
  subspace_orbit (B : Submodule ℚ (n → ℚ)) (ℓ : Nat.Primes) :
    M.IsSub (vecSpan (algebraMap ℚ ℂ) B) ↔
    (Set.range fun σ =>
      (vecSpan (algebraMap ℚ ℚ_[ℓ]) B).map (X.rhoAdic ℓ σ).val.mulVecLin).Finite
  stable (B : Submodule ℚ (n → ℚ)) (ℓ : Nat.Primes)
      (h : ∀ σ, MatStable (X.rhoAdic ℓ σ).val (vecSpan (algebraMap ℚ ℚ_[ℓ]) B)) :
    ∃ D, X.RealizationSubspace B D
  stable_complex (B : Submodule ℚ (n → ℚ))
      (h : ∀ g ∈ X.group, MatStable g.val (vecSpan (algebraMap ℚ ℂ) B)) :
    ∃ D, X.RealizationSubspace B D
  extension : ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
    (∀ v, M.IsHodge (vecMap (algebraMap ℚ ℂ) v) → LiteralInvariant (X.base h) M v) ∧
    (∀ B, M.IsSub (vecSpan (algebraMap ℚ ℂ) B) →
      ∃ D, (X.base h).RealizationSubspace B D)
  endo_iff (B : Matrix n n ℚ) :
    M.IsHom M (B.map (algebraMap ℚ ℂ)) ↔
    ∃ D : Matrix n n qbar, X.dR X (B.map (algebraMap ℚ ℂ)) = D.map (algebraMap qbar ℂ)
  endo_open (B : Matrix n n ℚ) (ℓ : Nat.Primes) :
    M.IsHom M (B.map (algebraMap ℚ ℂ)) ↔
    ∃ H : Subgroup (GK K), IsOpen (H : Set (GK K)) ∧ ∀ σ ∈ H,
      B.map (algebraMap ℚ ℚ_[ℓ]) * (X.rhoAdic ℓ σ).val =
        (X.rhoAdic ℓ σ).val * B.map (algebraMap ℚ ℚ_[ℓ])

/-- Simultaneous transport (when dR frames are identified via σ). -/
structure LiteralTransport (σ : GalC) (X : Sys K n) (Y : Sys L n)
    (M N : MHS n) (c : (ℓ : Nat.Primes) → GL n ℚ_[ℓ]) : Prop where
  vector (v : n → ℚ) (hv : M.IsHodge (vecMap (algebraMap ℚ ℂ) v)) :
    ∃ w, N.IsHodge (vecMap (algebraMap ℚ ℂ) w) ∧
      Y.P.val *ᵥ vecMap (algebraMap ℚ ℂ) w =
        vecMap σ.toRingHom (X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) v) ∧
      (∀ (ℓ : Nat.Primes), vecMap (algebraMap ℚ ℚ_[ℓ]) w =
        (c ℓ).val *ᵥ vecMap (algebraMap ℚ ℚ_[ℓ]) v) ∧
      (∀ (p : Nat.Primes) ι, (Y.ppD p ι).val *ᵥ vecMap (algebraMap ℚ (BD p)) w =
        (X.ppD p (ι.comp (galCRes σ).toRingHom)).val *ᵥ vecMap (algebraMap ℚ (BD p)) v)
  subspace (U : Submodule ℚ (n → ℚ)) (hv : M.IsSub (vecSpan (algebraMap ℚ ℂ) U)) :
    ∃ V, N.IsSub (vecSpan (algebraMap ℚ ℂ) V) ∧
      Y.dRSub (vecSpan (algebraMap ℚ ℂ) V) =
        vecSpan σ.toRingHom (X.dRSub (vecSpan (algebraMap ℚ ℂ) U)) ∧
      (∀ (ℓ : Nat.Primes), vecSpan (algebraMap ℚ ℚ_[ℓ]) V =
        (vecSpan (algebraMap ℚ ℚ_[ℓ]) U).map (c ℓ).val.mulVecLin) ∧
      (∀ (p : Nat.Primes) ι, (vecSpan (algebraMap ℚ (BD p)) V).map (Y.ppD p ι).val.mulVecLin =
        (vecSpan (algebraMap ℚ (BD p)) U).map
          (X.ppD p (ι.comp (galCRes σ).toRingHom)).val.mulVecLin)

open Filter

/-- Frobenius compatibility, semilinear and linearized, at a good place.

The `dcris` field identifies the dR map with the p-adic map via
comparison; `phi` exhibits the intertwining of crystalline Frobenius
(even on the full coefficient module); `iterate` is for A_v on dR.
Use together with D_cris identification.
-/
structure FrobeniusSquare (X : Sys K n) (Y : Sys K m)
    (B : Matrix m n ℚ) (D : Matrix m n K)
    (p : Nat.Primes) (ι : qbar →+* Qpbar p) : Prop where
  dcris (hu : localField K ι ≤ unram p) (x : n → localField K ι) :
    Y.pci p ι *ᵥ (BC.scalar hu ∘ (D.map (toLocal K ι) *ᵥ x)) =
      B.map (algebraMap ℚ (BC p)) *ᵥ (X.pci p ι *ᵥ (BC.scalar hu ∘ x))
  phi (x : n → BC p) :
    BC.φ ∘ (B.map (algebraMap ℚ (BC p)) *ᵥ x) =
      B.map (algebraMap ℚ (BC p)) *ᵥ (BC.φ ∘ x)
  iterate :
    Y.crLocal p ι * D.map (toLocal K ι) =
      D.map (toLocal K ι) * X.crLocal p ι

structure LiteralResults (geo : GeoPred) : Prop where
  tests : AllSys geo (fun _ _ _ _ _ X => ∀ M, X.HasMHS RI.hod M → LiteralTests X M)
  transport {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
      {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n) (Y : Sys L n)
      {σ : GalC} (hs : ConjugateField σ K L) {c} (h : SysConjugate geo σ X Y c)
      {M N} (hx : X.HasMHS RI.hod M) (hy : Y.HasMHS RI.hod N) :
    ∃ t, (∀ (ℓ : Nat.Primes), GeneralLinearGroup.map (stdEmb ℓ) (t ℓ) = c ℓ) ∧
      LiteralTransport σ X Y M N t
  intertwiner {K : IntermediateField ℚ ℂ} [NumberField K]
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (X : Sys K n) (Y : Sys K m) (hx : geo K X) (hy : geo K Y) (B : Matrix m n ℚ)
      (ℓ : Nat.Primes) (h : ∀ σ,
        B.map (algebraMap ℚ ℚ_[ℓ]) * (X.rhoAdic ℓ σ).val =
          (Y.rhoAdic ℓ σ).val * B.map (algebraMap ℚ ℚ_[ℓ])) :
    ∃ D, X.RealizationHom Y B D ∧
      ∀ᶠ p in cofinite, ∀ ι, FrobeniusSquare X Y B D p ι

end OAI.NumberTheory.Transcendence.MumfordTate.G
