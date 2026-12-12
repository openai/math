module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalOp


@[expose] public section
noncomputable section

open CongruenceSubgroup UpperHalfPlane ModularForm
open Nat (Primes)
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.Modularity

open MixedTate.Modular

class Bridge : Prop where
  adm (k : ℕ) : (A.rep k).IsAdm
  unitary (k : ℕ) : ∃ B : A.rep k →ₗ⋆[ℂ] A.rep k →ₗ[ℂ] ℂ,
    (∀ v, v ≠ 0 → B v v ≠ 0) ∧
    ∀ g v w, B ((A.rep k).ρ g v) ((A.rep k).ρ g w) =
      ((GLAd.detAbs g).val : ℂ) ^ (2 - (k:ℤ)) * B v w
  ext {k : ℕ} (v w : A.rep k) :
    (∀ g ∈ GLAd.K, v.val g = w.val g) → v = w
  extend {k : ℕ} (F : GLAd.K → ℍ → ℂ) :
    (∀ x, Global k (F x)) → IsLocallyConstant F →
    (∀ (γ : SL(2,ℤ)) (x y : GLAd.K), y.val = GLQr.ad (GLQr.sl γ) * x.val →
      F y = F x ∣[(k:ℤ)] γ⁻¹) →
    ∃ v : A.rep k, ∀ x : GLAd.K, v.val x.val = F x
  principal {k N : ℕ} [NeZero N] (v : A.rep k)
    (h : v ∈ (A.rep k).Fixed (GLAd.Kp N)) (g : GLAd) (hg : g ∈ GLAd.K) :
    InvAt k Γ(N) (v.val g)
  classical (k N : ℕ) [NeZero N] :
    ∃ e : (A.rep k).Fixed (GLAd.K1 N) ≃ₗ[ℂ] CuspForm (Gamma1 N) (k:ℤ),
      ∀ v, ⇑(e v) = v.val.val 1

  W_detect {k : ℕ} (v : A.rep k) : (∀ g, A.W k ((A.rep k).ρ g v) = 0) → v = 0
  W_n {k : ℕ} (v : A.rep k) (ψ : Af → ℂ) (hc : Continuous ψ)
      (hrat : ∀ x : ℚ, ψ (Af.rat x) = Complex.exp (-2 * Real.pi * Complex.I * x)) (x : Af) :
    A.W k ((A.rep k).ρ (GLAd.n x) v) = ψ x * A.W k v
  Q_eq {k : ℕ} (v : A.rep k) (g : GLAd) (r : ℚ) (hr : 0 < r) :
    Q r (v.val g) = r * A.W k ((A.rep k).ρ (GLAd.a
      (Ifd.rat (Units.mk0 r hr.ne')) * g) v)

  vec_one {m : ℕ} (f : NF m) : f.vec.val 1 = f
  vec_fixed {m : ℕ} (f : NF m) : f.vec ∈ (A.rep (m+2)).Fixed (GLAd.K1 f.level)
  vec_K0 {m : ℕ} (f : NF m) (g : GLAd.K0 f.level) :
    ∃ (γ : SL(2,ℤ)), γ ∈ Gamma0 f.level ∧
      GLQr.ad (GLQr.sl γ) * g.val ∈ GLAd.K1 f.level ∧
      (A.rep (m+2)).ρ g.val f.vec = f.eps (γ 1 1) • f.vec
  center {k : ℕ} (v : A.rep k) (r : ℚˣ) :
    (A.rep k).ρ (GLAd.z (Ifd.rat r)) v = (r.val:ℂ)^((k:ℤ)-2) • v
  W_vec {m : ℕ} (f : NF m) : A.W (m+2) f.vec = 1
  vec_T {m : ℕ} (f : NF m) (q : Primes) (h : f.Good q) :
    GLq.T ((A.rep (m+2)).pull (GLAd.single q)) f.vec = f.T q • f.vec
  vec_S {m : ℕ} (f : NF m) (q : Primes) (h : f.Good q) :
    GLq.S ((A.rep (m+2)).pull (GLAd.single q)) f.vec = f.S q • f.vec
  vec_U {m : ℕ} (f : NF m) (q : Primes) (h : ¬ f.Good q) :
    GLq.U ((A.rep (m+2)).pull (GLAd.single q)) f.vec = f.a q • f.vec
  extract {m : ℕ} (V : Subrepresentation (A.rep (m+2)).ρ) (N : ℕ) [NeZero N]
      (v : A.rep (m+2)) (hne : v ≠ 0) (hv : v ∈ V)
      (h : v ∈ (A.rep (m+2)).Fixed (GLAd.K1 N)) :
    ∃ f : NF m, f.level ∣ N ∧ f.vec ∈ V

end OAI.NumberTheory.Transcendence.Modularity
