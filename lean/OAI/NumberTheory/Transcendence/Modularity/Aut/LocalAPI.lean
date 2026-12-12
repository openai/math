module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalDefs

/-!
# Local GL₂ specifications

Main assembly node `GLq.Theory`. Standalone `GLq.Hecke` for
elementary unramified/Iwahori operators on all representations.
See separately Whittaker and trace APIs.

Statements in this file; proofs in other modules.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

/-- Normalized inverse-side positive Hecke operator at depth m.
Companion to LLC geometry calculations. -/
def upInv (q : Primes) (m : ℕ) (π : Rep ℂ (GLq q)) : Module.End ℂ π :=
  (q : ℂ)⁻¹ • (∑ i ∈ Finset.range (q : ℕ),
    π.ρ (n q (-((q : ℚ_[q]) ^ m * i)) * d q ((πq q)⁻¹)))

class Hecke : Prop where
  U_mem {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π} {m : ℕ} (hm : 0 < m)
      (hv : v ∈ π.Fixed (K1 q m)) : U π v ∈ π.Fixed (K1 q m)
  T_mem {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π}
      (hv : v ∈ π.Fixed (K q)) : T π v ∈ π.Fixed (K q)
  W_mem {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π}
      (hv : v ∈ π.Fixed (I q)) : π.ρ (W q) v ∈ π.Fixed (I q)
  W_W {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π}
      (hv : v ∈ π.Fixed (I q)) : π.ρ (W q) (π.ρ (W q) v) = S π v
  trI_mem {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π}
      (hv : v ∈ π.Fixed (I q)) : trI π v ∈ π.Fixed (K q)
  trI_fixed {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π}
      (hv : v ∈ π.Fixed (K q)) : trI π v = ((q : ℕ) + 1) • v
  trI_W {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π}
      (hv : v ∈ π.Fixed (K q)) : trI π (π.ρ (W q) v) = T π v
  trI_W_I {R : Type} [CommRing R] {q} {π : Rep.{0} R (GLq q)} {v : π}
      (hv : v ∈ π.Fixed (I q)) : trI π (π.ρ (W q) v) = U π v + π.ρ (W q) v

class Principal : Prop where
  ps_adm {q} (α β : X q) : (PS α β).IsAdm
  open_cut {q} {α β : X q} (f : PS α β) (hf : f.val 1 = 0) :
    ∀ᶠ x in cocompact ℚ_[q], f.val (w q * n q x) = 0
  exists_sec {q} {α β : X q} (H : Subgroup (GLq q)) (ho : IsOpen (H : Set (GLq q)))
      (χ : H →* ℂ) (hc : IsLocallyConstant χ)
      (he : ∀ (b : B q) (h : (b : GLq q) ∈ H), psChar α β b = χ ⟨b, h⟩) :
    ∃ f : PS α β, f.val 1 = 1 ∧ (∀ g, f.val g ≠ 0 →
      ∃ (b : B q), (b : GLq q)⁻¹ * g ∈ H) ∧
      ∀ g : H, (PS α β).ρ g f = χ g • f
  exists_const {q} {α β : X q} (H : Subgroup (GLq q)) (ho : IsOpen (H : Set (GLq q)))
      (S : Set (GLq q))
      (hr : ∀ g : GLq q, ∃! s : S, ∃ (b : B q) (h : H),
        g = (b : GLq q) * s.val * (h : GLq q))
      (he : ∀ s : S, ∀ b : B q, s.val⁻¹ * (b : GLq q) * s.val ∈ H → psChar α β b = 1) :
    ∃ f : PS α β, f ∈ (PS α β).Fixed H ∧ ∀ s : S, f.val s.val = 1

/-- Classification (just generic representations and PS embeddings). -/
class Classify : Prop where
  cases {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) :
    (∃ α β, HasParam π α β) ∨ Super π
  hasParam_not_super {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : HasParam π α β) : ¬Super π
  ps_symm {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : IsPS π α β) : IsPS π β α
  ps_regular {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : IsPS π α β) : α ≠ ν q * β
  hasParam_unique {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β α' β'} (hp : HasParam π α β) (hp' : HasParam π α' β') :
    α = α' ∧ β = β' ∨ α = β' ∧ β = α'
  st_unique {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {χ χ'} (hp : IsSt π χ) (hp' : IsSt π χ') : χ = χ'
  ps_not_st {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : IsPS π α β) (χ) : ¬ IsSt π χ
  param_equiv {q} {π σ : Rep.{0} ℂ (GLq q)} (h : Generic π) (h' : Generic σ)
      {α β} (hp : HasParam π α β) (hp' : HasParam σ α β) : π.IsEquiv σ
  central_exists {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) : ∃! χ, IsCentral π χ
  hasParam_central {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : HasParam π α β) : IsCentral π (ν q * α * β)
  st_central {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {χ} (hp : IsSt π χ) : IsCentral π (χ ^ 2)
  generic_twist {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) (μ : X q) :
    Generic (twist π μ)
  ps_twist {q} {π : Rep.{0} ℂ (GLq q)}
      {α β} (hp : IsPS π α β) (μ) : IsPS (twist π μ) (μ * α) (μ * β)
  st_twist {q} {π : Rep.{0} ℂ (GLq q)}
      {χ} (hp : IsSt π χ) (μ) : IsSt (twist π μ) (μ * χ)
  super_twist {q} {π : Rep.{0} ℂ (GLq q)}
      (hp : Super π) (μ) : Super (twist π μ)

/-- Arithmetic Hecke eigenvalues convention. -/
def Satake {q : Primes} (α β : X q) := α (πq q) + β (πq q)

def centVal {q : Primes} (α β : X q) := α (πq q) * β (πq q) / (q : ℂ)

def BothUnram {q : Primes} (α β : X q) := iner q α = 1 ∧ iner q β = 1

def wSpace {q} (π : Rep ℂ (GLq q)) (c : ℂ) : Submodule ℂ π :=
  π.Fixed (I q) ⊓ LinearMap.ker (π.ρ (W q) - c • LinearMap.id)

/-- Spherical/Iwahori formulas in the generic case. -/
class Spherical : Prop where
  k_iff {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) :
    π.Fixed (K q) ≠ ⊥ ↔ ∃ α β, IsPS π α β ∧ BothUnram α β
  k_dim {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) (hk : π.Fixed (K q) ≠ ⊥) :
    Module.finrank ℂ (π.Fixed (K q)) = 1
  i_iff {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) :
    π.Fixed (I q) ≠ ⊥ ↔ π.Fixed (K q) ≠ ⊥ ∨ ∃ χ, IsSt π χ ∧ iner q χ = 1
  T_spherical {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : IsPS π α β) {v} (hv : v ∈ π.Fixed (K q)) :
    T π v = Satake α β • v
  S_param {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : HasParam π α β) (v) : S π v = centVal α β • v
  gap {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : IsPS π α β) (hu : BothUnram α β) :
    Satake α β ^ 2 ≠ ((q : ℂ) + 1)^2 * centVal α β
  i_dim_spherical {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (hk : π.Fixed (K q) ≠ ⊥) :
    Module.finrank ℂ (π.Fixed (I q)) = 2
  w_dim_spherical {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (hk : π.Fixed (K q) ≠ ⊥) (c : ℂ) (hc : ∀ v, S π v = c^2 • v) :
    Module.finrank ℂ (wSpace π c) = 1
  w_k_nondup {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {v} (hv : v ∈ π.Fixed (K q)) (hw : π.ρ (W q) v ∈ π.Fixed (K q)) : v = 0
  trI_pair_exists {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (v w) (hv : v ∈ π.Fixed (K q)) (hw : w ∈ π.Fixed (K q)) :
    ∃ x ∈ π.Fixed (I q), trI π x = v ∧ trI π (π.ρ (W q) x) = w
  trI_pair_ker {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (hk : π.Fixed (K q) ≠ ⊥)
      {x} (hx : x ∈ π.Fixed (I q)) (ht : trI π x = 0)
      (hw : trI π (π.ρ (W q) x) = 0) : x = 0
  i_dim_st {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {χ} (hp : IsSt π χ) (hu : iner q χ = 1) :
    Module.finrank ℂ (π.Fixed (I q)) = 1
  W_st {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {χ} (hp : IsSt π χ) (hu : iner q χ = 1)
      {v} (hv : v ∈ π.Fixed (I q)) :
    π.ρ (W q) v = (-χ (πq q)) • v
  U_st {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {χ} (hp : IsSt π χ) (hu : iner q χ = 1)
      {v} (hv : v ∈ π.Fixed (I q)) :
    U π v = χ (πq q) • v

class Levels : Prop where
  kOne_exists {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) :
    ∃ n, π.Fixed (K1 q n) ≠ ⊥
  kOne_bounded (q) (m : ℕ) :
    ∃ n, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
      π.Fixed (Kp q m) ≠ ⊥ → π.Fixed (K1 q n) ≠ ⊥
  /-- Useful for Euler factors at higher conductor and trivial center:
  U cannot have a nonzero eigenvalue at such primes. -/
  i_of_U {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {χ} (hp : IsCentral π χ) (hu : iner q χ = 1)
      {m v} (hv : v ∈ π.Fixed (K1 q (m+1))) {c : ℂ} (hc : c ≠ 0)
      (he : U π v = c • v) : v ∈ π.Fixed (I q)
  /-- At conductor one and unramified center. -/
  kOne_one {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {χ} (hp : IsCentral π χ) (hu : iner q χ = 1) :
    π.Fixed (K1 q 1) = π.Fixed (I q)
  dim_bounded {q} (H : Subgroup (GLq q)) (ho : IsOpen (H : Set (GLq q))) :
    ∃ n, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π → Module.finrank ℂ (π.Fixed H) ≤ n
  mult_bounded {q} (t : Test ℂ (GLq q)) :
    ∃ n, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π → t.mult π ≤ n

class Readout : Prop where
  ksup {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (hp : Super π) :
    ∃ v : π, v ≠ 0 ∧ ∀ k : K q, ∃ m : ℕ, m ≠ 0 ∧
      ∑ i ∈ Finset.range m, π.ρ (n q 1 ^ i) (π.ρ k v) = 0
  upInv_spec {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {α β} (hp : IsPS π α β)
      {m : ℕ} {v : π} (hv : v ∈ π.Fixed (Kp q m)) (hne : v ≠ 0)
      {c : ℂ} (hc : c ≠ 0) (he : upInv q m π v = c • v)
      (u : ℚ_[q]ˣ) {b : ℂ} (hb : π.ρ (d q u) v = b • v) :
    (c = α ((πq q)⁻¹) ∧ b = α u) ∨ (c = β ((πq q)⁻¹) ∧ b = β u)

def HasIner {q} (π : Rep.{0} ℂ (GLq q)) (x y : XI q) : Prop :=
  ∃ α β, HasParam π α β ∧ iner q α = x ∧ iner q β = y

class Types : Prop where
  /-- Character test for principal-series inertia, and universal
  scalar operator on that type (also for Steinberg). -/
  param_test {q} (x y : XI q) :
    ∃ (t : Test ℂ (GLq q)), t.H ≤ K q ∧ t.n = 1 ∧
      (∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
        (0 < t.mult π ↔ HasIner π x y)) ∧
      ∀ u : ℚ_[q]ˣ, ∃ Z : MonoidAlgebra ℂ (GLq q),
        ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
        ∀ α β, HasParam π α β →
        ∀ (f : t.Hom π) v, π.ρ.asAlgebraHom Z (f v) = (α u + β u) • f v
  /-- Supercuspidal test determining up to unramified twist. -/
  super_test {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (hp : Super π) :
    ∃ (t : Test ℂ (GLq q)), t.H = K q ∧ t.rep.IsIrred ∧ 0 < t.mult π ∧
      ∀ (σ : Rep.{0} ℂ (GLq q)), Generic σ → 0 < t.mult σ →
        Super σ ∧ ∃ χ : X q, iner q χ = 1 ∧ σ.IsEquiv (twist π χ)
  /-- Tame principal-series criterion. -/
  dia_iff {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (hI : (I q).IsCO) (x y : XT q) :
    0 < (Test.ofChar hI (dia q x y) (dia_lc q x y)).mult π ↔
      HasIner π (tame q x) (tame q y)
  dia_le_two {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      (hI : (I q).IsCO) (x y : XT q) :
    (Test.ofChar hI (dia q x y) (dia_lc q x y)).mult π ≤ 2
  force_super (q) (m : ℕ) (hm : 0 < m) (hK : (Kp q m).IsCO) :
    ∃ (χ : Kp q m →* ℂ) (hc : IsLocallyConstant χ),
      (∀ g, χ g ^ (q : ℕ) = 1) ∧
      ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
        0 < (Test.ofChar hK χ hc).mult π → Super π

/-- Core local GL₂ theory. Assembly node. -/
class Theory : Prop extends Hecke, Principal, Classify, Spherical, Levels, Readout, Types

theorem Theory.assemblyStep [Hecke] [Principal] [Classify] [Spherical]
    [Levels] [Readout] [Types] : Theory where
  toHecke := inferInstance
  toPrincipal := inferInstance
  toClassify := inferInstance
  toSpherical := inferInstance
  toLevels := inferInstance
  toReadout := inferInstance
  toTypes := inferInstance

end OAI.NumberTheory.Transcendence.Modularity.GLq
