module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerCert
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Local

/-! # Searching for local certificates

The `Cert` property over various fields suffices later; the
polynomial data of certificates won't be needed effectively.
So the only outputs we ask for in the algorithm are

* a dimension `d` for all local certificates;
* a bound past which we can have certificates also in
  residue characteristic on reducing polynomial data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

open Effective Arith.Local

/-- Base change a family of equations. -/
def eqs {I R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (P : I → Eqn n R) : I → Eqn n S :=
  fun i ↦ MvPolynomial.map f (P i)

omit [DecidableEq n] [Fintype n] in
lemma eqs_eqs {I R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (P : I → Eqn n R) :
    eqs g (eqs f P) = eqs (g.comp f) P :=
  funext fun _ ↦ MvPolynomial.map_map ..

namespace UR

variable (p : Nat.Primes)

abbrev O : Type := integers (unram p)

open IsLocalRing

def inc : O p →+* Qpbar p :=
  (algebraMap (unram p) (Qpbar p)).comp (integers _).subtype

lemma inc_apply (x : O p) : inc p x = x.val.val := rfl

lemma inc_injective : Function.Injective (inc p) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

def red : O p →+* kbar p :=
  (residue _).comp (algebraMap (O p) (integers (Qpbar p)))

lemma reduce_inc (x : O p) : reduce p (inc p x) = red p x := by
  have h : ((algebraMap (O p) (integers (Qpbar p)) x).val) = inc p x :=
    coe_algebraMap_integers x
  rw [← h]
  exact reduce_coe p _

lemma inc_Zp (x : ℤ_[p]) : inc p (algebraMap ℤ_[p] _ x) = Zp_Qpbar p x := by
  rw [inc_apply, coe_algebraMap_zp_integers]
  rfl

lemma red_Zp (x : ℤ_[p]) : red p (algebraMap ℤ_[p] _ x) = Zp_kbar p x :=
  RingHom.congr_fun (Zp_charP_unique p ((red p).comp _) _) x

end UR

variable {r a m : ℕ}

structure LocalCert (G : Model n) (μ : Cochar n qbar)
    (p : Nat.Primes) (B d : ℕ) (ν : Fin r → Cochar n (Qpbar p))
    (wt : Fin r → Fin m → ℤ)
    (eqns : Fin a → Eqn n (Qpbar p)) (χ : Fin m → Eqn n (Qpbar p)) : Prop where
  orbit : ∀ j, ∃ ι, μ.map ι = ν j
  generic : Cert G ν B d wt eqns χ
  completed : Cert G (fun j ↦ (ν j).base ℂ_[p]) B d wt
    (eqs (algebraMap _ _) eqns) (eqs (algebraMap _ _) χ)

/-- Existence of certificates locally at each prime.
For large primes, the choice can be made compatible with a
certificate over the residue field (except as regards cocharacters). -/
structure LocalCerts (G : Model n) (μ : Cochar n qbar) (B d b : ℕ) : Prop where
  all (p : Nat.Primes) : ∃ r a m ν wt eqns χ,
    LocalCert (r := r) (a := a) (m := m) G μ p B d ν wt eqns χ
  large (p : Nat.Primes) : b < p.val → ∃ r a m ν ν' wt eqns χ,
    LocalCert (r := r) (a := a) (m := m) G μ p B d ν wt
      (eqs (UR.inc p) eqns) (eqs (UR.inc p) χ) ∧
    Cert G ν' B d wt (eqs (UR.red p) eqns) (eqs (UR.red p) χ)

class CertSearch : Prop where
  can : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (μ : Cochar n qbar) (B : ℕ),
    ALL (_ : Generating G μ) (_ : 0 < B),
      FIND t : ℕ × ℕ, LocalCerts G μ B t.1 t.2)

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
