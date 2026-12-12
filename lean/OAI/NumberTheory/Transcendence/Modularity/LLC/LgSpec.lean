module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgCompat

/-!
# Weight two local compatibility specification

The Steinberg multiplicative line has character χ divided by ν (the
norm), with arithmetic Artin. For supercuspidals we only need
irreducibility and inertial traces depending on the representation
up to unramified twist.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open Arith Arith.Local Matrix GLq

structure Attached₂ (p : Primes) (rho : NF 0 → GR GQ ℂ) : Prop where
  continuous (f : NF 0) : Continuous ((rho f).map (ιp p).symm.toRingHom)
  odd (f : NF 0) : (rho f).det conjQ = -1
  unram (f : NF 0) {q} : q ≠ p → f.Good q → ((rho f).loc q).Unram
  trace_frob (f : NF 0) {q} : q ≠ p → f.Good q → (rho f).tr (FrobQ q) = f.T q
  det_frob (f : NF 0) {q} : q ≠ p → f.Good q → ((rho f).det (FrobQ q)).val = q * f.S q
  compat (f : NF 0) {q} : q ≠ p → Compat (f.loc q) ((rho f).loc q)
  ps (f : NF 0) {q} : q ≠ p → ∀ {α β}, IsPS (f.loc q) α β →
    ((rho f).loc q '' (inertia q : Set (GQp q))).Finite
  st (f : NF 0) {q} : q ≠ p → ∀ {χ}, IsSt (f.loc q) χ →
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ {x g}, IsArt q x g →
      ((rho f).loc q g).val *ᵥ v = (χ x / ν q x) • v
  st_ram (f : NF 0) {q} : q ≠ p → ∀ {χ}, IsSt (f.loc q) χ →
    ∃ g ∈ inertia q, ∃ x, IsArt q x g ∧
      ((rho f).loc q g).val ≠ χ x • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  super (f : NF 0) {q} : q ≠ p → Super (f.loc q) → ((rho f).loc q).AbsIrr
  super_congr (f f' : NF 0) {q} : q ≠ p → Super (f.loc q) →
    ∀ {χ}, iner q χ = 1 → (f'.loc q).IsEquiv (GLq.twist (f.loc q) χ) →
    ∀ g ∈ inertia q, ((rho f).loc q).tr g = ((rho f').loc q).tr g

class DelTwo : Prop where
  exists_rho (p : Primes) : ∃ rho, Attached₂ p rho

end OAI.NumberTheory.Transcendence.Modularity
