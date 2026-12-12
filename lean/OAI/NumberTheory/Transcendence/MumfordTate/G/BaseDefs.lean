module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.MatchDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups

namespace MumfordTate

/-- Closure properties of a geometric class, including the subquotient
descent to systems over ℚ. -/
structure GeoClosed (geo : GeoPred) : Prop where
  tens (K : IntermediateField ℚ ℂ) [NumberField K] : (geo K).TensorClosed
  base {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
    (hX : geo K X) (h : K ≤ L) : geo L (X.base h)
  descend {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
    (hX : geo K X) :
    ∃ (m : FI) (Y : Sys ⊥ m), geo ⊥ Y ∧ X.Subquotient (Y.base bot_le)

/-- Property of systems holds on a specified class. -/
def AllSys (geo p : GeoPred) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
    (X : Sys K n), geo K X → p K X

/-- Property of systems over ℚ holds on a specified class. -/
def AllRat (geo : GeoPred) (p : RSys.Pred ⊥ (RI ⊥)) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n), geo ⊥ X → p X

end MumfordTate

variable {K L : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

namespace Groups

/-- Regard a field automorphism as an automorphism over ℚ. -/
def galCEqv : GalC ≃* Gal(ℂ/ℚ) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ) (map_ratCast σ)
  invFun σ := σ.toRingEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
lemma galCEqv_apply (σ : GalC) (x) : galCEqv σ x = σ x := rfl

@[simp]
lemma galCEqv_symm_apply (σ) (x) : galCEqv.symm σ x = σ x := rfl

/-- Restriction of an automorphism to the algebraic numbers. -/
def galCRes : GalC →* GQ := galRes.comp galCEqv.toMonoidHom

@[simp]
lemma galCRes_coe (σ : GalC) (x : qbar) : (galCRes σ x : ℂ) = σ x :=
  coe_galRes (galCEqv σ) x

lemma Fixes.galCRes_mem {σ : GalC} (h : Fixes σ K) : galCRes σ ∈ GK K := by
  rw [mem_GK]
  intro x hx
  rw [Subtype.ext_iff, galCRes_coe]
  exact h ⟨x, hx⟩

/-- Restriction as element of Γ_K. -/
def Fixes.resGK {σ : GalC} (h : Fixes σ K) : GK K := ⟨galCRes σ, h.galCRes_mem⟩

@[simp]
lemma Fixes.resGK_val {σ : GalC} (h : Fixes σ K) : h.resGK.val = galCRes σ := rfl

/-- Restriction as element of Γ_ℚ. -/
def resBot (σ : GalC) : GK ⊥ := ⟨galCRes σ, by simp⟩

@[simp]
lemma resBot_val (σ : GalC) : (resBot σ).val = galCRes σ := rfl

open MumfordTate
namespace RSys

variable (X : Sys K n)

/-- Algebraic monodromy group. For étale systems, this is simply Zariski
closure of the image, over ℂ by the chosen embedding of ℚ_ℓ. -/
def etGroup (ℓ : Nat.Primes) : Subgroup (GL n ℂ) :=
  zSubgroupClosure (Set.range (X.rho ℓ))

lemma zClosed_etGroup (ℓ : Nat.Primes) :
    ZClosed (X.etGroup ℓ : Set (GL n ℂ)) :=
  zClosed_zSubgroupClosure ..

lemma rho_mem_etGroup (ℓ σ) : X.rho ℓ σ ∈ X.etGroup ℓ :=
  subset_zSubgroupClosure _ (Set.mem_range_self σ)

lemma etGroup_le_group (ℓ) : X.etGroup ℓ ≤ X.group :=
  zSubgroupClosure_minimal
    (Set.range_subset_iff.mpr (fun σ => X.rho_mem_group ℓ σ)) X.zClosed_group

/-- The monodromy groups all come from a single subgroup over ℚ. -/
def CommonEt : Prop :=
  ∃ H : Subgroup (GL n ℂ), DefinedOver ℚ (H : Set (GL n ℂ)) ∧ ∀ ℓ, X.etGroup ℓ = H

/-- Assertion of common rational comparisons on rational vectors
invariant at a single prime. -/
def FixedVectorLemma (X : Sys ⊥ n) : Prop :=
  ∀ (p : Nat.Primes) (v : n → ℂ), IsRationalPoint ℚ v →
    (∀ σ, (X.rho p σ).val *ᵥ v = v) →
    IsRationalPoint ℚ (X.P.val *ᵥ v) ∧ ∀ ι, (X.pp p ι).val *ᵥ v = X.P.val *ᵥ v

/-- Group comparison except for the Mumford–Tate assertion. Says:

* algebraic monodromy at all primes matches the system group,
* each component is defined over ℚ (formulated on points:
  any twist stays in the same component),
* the component quotient maps from Galois are given by the jump formula,
* all p-adic comparison matrices lie in the component of the torsor through P. -/
structure ArithmeticComparison : Prop where
  etale : X.Etale
  etGroup_eq (ℓ) : X.etGroup ℓ = X.group
  twists {g} (hg : g ∈ X.group) (τ : GalC) :
    g⁻¹ * twist τ g ∈ zIdentityComponent X.group
  jump_component (ℓ) {σ : GalC} (h : Fixes σ K) :
    (X.jump σ)⁻¹ * X.rho ℓ h.resGK ∈ zIdentityComponent X.group
  pad_mem (p ι) : X.T (.pad p ι) ∈ zIdentityComponent X.group

lemma ArithmeticComparison.commonEt {X : Sys K n} (h : X.ArithmeticComparison) :
    X.CommonEt :=
  ⟨_, X.definedOver_group, h.etGroup_eq⟩

/-- Properties needed of an Artin system associated to a number field L. -/
structure ArtinFor (X : Sys ⊥ n) (L : IntermediateField ℚ ℂ) : Prop where
  rat (ℓ g) : IsRationalPoint ℚ (X.rho ℓ g)
  finite (ℓ) : (Set.range (X.rho ℓ)).Finite
  mem_GK (ℓ g) : X.rho ℓ g = 1 → g.val ∈ GK L
  jump (ℓ σ) : X.jump σ = X.rho ℓ (resBot σ)
  pp (p ι) : X.pp p ι = X.P

end RSys
end Groups

namespace MumfordTate

/-- Availability of Artin systems (can take the system of Spec L). -/
def ArtinSupply (geo : GeoPred) : Prop :=
  ∀ (L : IntermediateField ℚ ℂ) [NumberField L],
    ∃ (m : FI) (X : Sys ⊥ m), geo ⊥ X ∧ X.ArtinFor L

/-- Hypothesis on all geometric systems over ℚ. -/
def CommonEtAll (geo : GeoPred) : Prop :=
  AllRat geo (fun _ _ _ X => X.CommonEt)

/-- Hypothesis on all geometric systems over ℚ. -/
def FixedVectorAll (geo : GeoPred) : Prop :=
  AllRat geo (fun _ _ _ X => X.FixedVectorLemma)

/-- Pairs of systems that are conjugate by virtue of coming from a
single system over ℚ. Étale transports are given by Galois on that system. -/
def ConjugateBase (geo : GeoPred) (σ : GalC) :
    RSys.MatchPred K (RI K) L (RI L) Nat.Primes :=
  fun ⦃m⦄ _ _ X Y c =>
    ∃ Z : Sys ⊥ m, geo ⊥ Z ∧ X = Z.base bot_le ∧ Y = Z.base bot_le ∧
    ∀ ℓ, c ℓ = Z.rho ℓ (resBot σ)

/-- Conjugacy via matched presentations. The dR frames are matched, and one
keeps track of étale transports. Used for L the σ-conjugate of K. -/
abbrev SysConjugate (geo : GeoPred) (σ : GalC) :
    RSys.MatchPred K (RI K) L (RI L) Nat.Primes :=
  RSys.Matches σ (ConjugateBase geo σ)

end MumfordTate

open MumfordTate

namespace Groups.RSys

variable (X : Sys K n) (t : Sys K Unit)

@[simp]
lemma lineTwist_rho (p σ) :
    (X.lineTwist t).rho p σ = gl1 (t.rho p σ) • X.rho p σ := rfl

@[simp]
lemma linePow_rho (a : ℤ) (p σ) : (t.linePow a).rho p σ = t.rho p σ ^ a := rfl

@[simp]
lemma tateTwist_rho (a : ℤ) (p σ) :
    (X.tateTwist t a).rho p σ = (gl1 (t.rho p σ) ^ a) • X.rho p σ :=
  X.tateTwist_T t a _

@[simp]
lemma lineTwist_pp (p ι) :
    (X.lineTwist t).pp p ι = gl1 (t.pp p ι) • X.pp p ι := by
  rw [pp, pp, pp, lineTwist_P, lineTwist_T, map_mul, gl_smul_mul_smul]

@[simp]
lemma linePow_pp (a : ℤ) (p ι) : (t.linePow a).pp p ι = t.pp p ι ^ a :=
  (Commute.mul_zpow (gl_unit_comm t.P (t.T (.pad p ι))) a).symm

@[simp]
lemma tateTwist_pp (a : ℤ) (p ι) :
    (X.tateTwist t a).pp p ι = (gl1 (t.pp p ι) ^ a) • X.pp p ι := by
  rw [tateTwist, lineTwist_pp, linePow_pp, map_zpow]

lemma base_lineTwist (h : K ≤ L) :
    (X.lineTwist t).base h = (X.base h).lineTwist (t.base h) := rfl

lemma base_linePow (a : ℤ) (h : K ≤ L) :
    (t.linePow a).base h = (t.base h).linePow a := rfl

lemma base_tateTwist (a : ℤ) (h : K ≤ L) :
    (X.tateTwist t a).base h = (X.base h).tateTwist (t.base h) a := rfl

end Groups.RSys
end OAI.NumberTheory.Transcendence
