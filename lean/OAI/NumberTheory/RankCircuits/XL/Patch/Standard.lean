module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Sail
public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet
public import Mathlib.Algebra.FreeAlgebra

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]

variable (a : Anchor p) (S R : Finset Primes)

/-- Allowed bad primes S; R are switchable. -/
structure Zone : Prop where
  prime : p.val = 3 ∨ p.val = 5
  adequate : a.bar.Adequate
  mem : p ∈ S
  outside : ∀ q ∉ S, a.bar.Ur q
  sub : R ⊆ S
  notMem : p ∉ R
  switch : ∀ q ∈ R, a.bar.Ur q
  fixed : ∀ q ∈ S, q ∉ R → q ≠ p → ¬ a.bar.ScalarI q

variable {a} in
structure Endpt (Z : Packet a) (U : Finset Primes) : Prop where
  sub : U ⊆ R
  st : ∀ q ∈ U, Z.Strict q
  ur : ∀ q ∈ R, q ∉ U → Z.Ur q
  solid : U.Nonempty → Z.Solid

abbrev Script (p : Primes) := FreeAlgebra ℤ_[p] GQ

variable {a} in
/-- Characteristic zero evaluation. -/
abbrev page (Z : Packet a) : Script p →ₐ[ℤ_[p]] QL p :=
  FreeAlgebra.lift _ Z.tr

def resTr (g : GQ) : ℤ_[p] := (a.bar.tr g).val

variable {a} in
def ownTr (Z : Packet a) (g : GQ) : ℤ_[p] := unink (Z.tr g)

variable (wheel : Kq p →* End ℤ_[p] H) (tr : GQ → End ℤ_[p] H)

/-- Script action. -/
abbrev play : Script p →ₐ[ℤ_[p]] End ℤ_[p] H := FreeAlgebra.lift _ tr

def Eigen (v : GQ → ℤ_[p]) (x : H) : Prop :=
  ∀ g, tr g x = v g • x

variable {a} in
/-- Detecting support at Z by finitely many torsion classes at each precision. -/
def Visible (M : Submodule ℤ_[p] H) (Z : Packet a) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ s : Finset H, (∀ x ∈ s, x ∈ M) ∧
    ∀ f, (∀ x ∈ s, play tr f x = 0) → ‖page Z f‖ < ε

variable {a} in
/-- Spectral support of x contained in a given sample. -/
def Supported (s : Finset (Packet a)) (x : H) : Prop :=
  ∀ f, (∀ Z ∈ s, page Z f = 0) → play tr f x = 0

variable {a} in
def Sun (M : Submodule ℤ_[p] H) (Y : Packet a) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, ∃ x ∈ M, addOrderOf x = p.val ^ m ∧
    Cool (kPieces wheel) (C*m) x ∧ Eigen tr (ownTr Y) x

/-- Unramified eigenspace at a special chamber. -/
structure Test (q : Primes) (x : H) : Prop where
  sign : ∃ s : ℤˣ, tr (loc q (frob q)) x = ((s : ℤ) * ((q.val : ℤ) + 1)) • x
  fixed : ∀ i ∈ inertia q, ∀ g : GQ, tr (loc q i * g) x = tr g x

/-- Raising/lowering transition. The precision loss function must be
uniform over Seasons. -/
def Pass {ι : Type} (J : ι → End ℤ_[p] H) (q : Primes) (loss : ℕ → ℕ)
    (M M' : Submodule ℤ_[p] H) : Prop :=
  ∀ (m d : ℕ) (v : GQ → ℤ_[p]), ∀ x ∈ M,
    Cool (gust wheel J) d x → Eigen tr v x → p.val ^ loss m • x ≠ 0 → Test tr q x →
    ∃ x' ∈ M', Cool (gust wheel J) d x' ∧ Eigen tr v x' ∧ p.val ^ m • x' ≠ 0

/-- Base level. -/
structure Base (M : Submodule ℤ_[p] H) : Prop where
  holds_wheel : Holds (⇑wheel) M
  holds_tr : Holds tr M
  finite : {x | x ∈ M ∧ p.val • x = 0 ∧ FixedBall wheel 2 x}.Finite
  gk : ∃ C : ℕ, ∀ (m : ℕ) (s : Finset H),
    (∀ x ∈ s, x ∈ M ∧ p.val • x = 0 ∧ Eigen tr (resTr a) x ∧ FixedBall wheel (m+2) x) →
    s.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C)

section
variable {a} in
/-- Spectral constraints. -/
structure Allowed (Q U : Finset Primes) (thin : Option Primes) (Z : Packet a) : Prop where
  outside : ∀ q ∉ S ∪ Q, Z.Ur q
  ur : ∀ q ∈ R, q ∉ U → Z.Ur q
  st : ∀ q, thin = some q → Z.St q

variable (n : ℕ) {Q : Finset Primes} (J : Q → End ℤ_[p] H)

/-- Level including auxiliaries indexed by Q. -/
structure Layer (U : Finset Primes) (thin : Option Primes) (M : Submodule ℤ_[p] H) : Prop where
  holds_wheel : Holds (⇑wheel) M
  holds_tr : Holds tr M
  holds_diam : Holds J M
  sail : Sail wheel J n M
  spectral : ∀ x ∈ M, ∃ s : Finset (Packet a),
    (∀ Z ∈ s, Allowed S R Q U thin Z) ∧ Supported tr s x

/-- Control between base and main layer. -/
structure Control (V W : Submodule ℤ_[p] H) : Prop where
  sub : V ≤ W
  fixed : ∀ x ∈ V, ∀ i, J i x = x
  descend : ∃ s : Finset (End ℤ_[p] H), s.card ≤ 2 ^ Q.card ∧
    (∀ f ∈ s, (∀ g, Commute f (wheel g)) ∧ ∀ g, Commute f (tr g)) ∧
    ∀ x ∈ W, (∀ i, J i x = x) →
      (∀ f ∈ s, f x ∈ V) ∧ ((∀ f ∈ s, f x = 0) → x = 0)
  inertia_tr : ∀ i : Q, ∃ g ∈ inertia i.val, ∀ x ∈ W,
    J i (J i x) + x = J i (tr (loc i.val g) x)

end

variable (V : Finset Primes → Submodule ℤ_[p] H)

/-- One Taylor-Wiles stage, with horizontal edges between levels. -/
structure Season (loss : Primes → ℕ → ℕ) (n : ℕ) (Q : Finset Primes) where
  J : Q → End ℤ_[p] H
  diamonds : Diamonds wheel J
  comm_tr (i g) : Commute (J i) (tr g)
  W : Finset Primes → Submodule ℤ_[p] H
  T : Primes → Finset Primes → Submodule ℤ_[p] H
  main {U} (h : U ⊆ R) : Layer a S R wheel tr n J U none (W U)
  thin {U q} (h : U ⊆ R) (hq : q ∈ U) : Layer a S R wheel tr n J U (some q) (T q U)
  sub {U q} (h : U ⊆ R) (hq : q ∈ U) : T q U ≤ W U
  control {U} (h : U ⊆ R) : Control wheel tr J (V U) (W U)
  raise {U q} (h : U ⊆ R) (hq : q ∈ U) :
    Pass wheel tr J q (loss q) (W (U.erase q)) (T q U)
  lower {U q} (h : U ⊆ R) (hq : q ∈ U) :
    Pass wheel tr J q (loss q) (W U) (W (U.erase q))

/-- A system enabling the patching argument. -/
structure Spring : Prop where
  spin : Spin wheel
  wheel_tr (k g) : Commute (wheel k) (tr g)
  pair (g g') : Commute (tr g) (tr g')
  base {U} (h : U ⊆ R) : Base a wheel tr (V U)
  seasons : ∃ loss, ∀ n ≥ 1, ∀ Q, a.Aux S n Q →
    Nonempty (Season a S R wheel tr V loss n Q)

/-- The finite patching claim, with Euler-trace precision and depth controlled. -/
class Standard : Prop where
  lift {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
      {a : Anchor p} {S R : Finset Primes} (zone : Zone a S R)
      {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
      {V : Finset Primes → Submodule ℤ_[p] H} (spring : Spring a S R wheel tr V)
      {Z Y : Packet a} {U L : Finset Primes} (start : Endpt R Z U)
      (detect : Visible tr (V U) Z) (goal : Endpt R Y L) (solid : Y.Solid)
      (good : ∀ q ∉ S, Y.Ur q)
      (profiles : ∀ q ∈ S, q ∉ R → q ≠ p → Z.profile q = Y.profile q) :
    Sun wheel tr (V L) Y

end
end OAI.NumberTheory.RankCircuits.XL.Patch
