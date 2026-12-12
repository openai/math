module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitDefs
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.Eff.MoreData

/-!
# Effective computation of modules of Galois orbits

`rhoData` asks to compute the image of ρ at every finite level.
`OrbitExact` asks to compute the lattice and level in (E-span);
`OrbitCongruences` computes the remaining finite datum in orbitSpan.
`OrbitOracle` is a weaker auxiliary task (cf. the tree search in §E.4).

`OracleToolkit` collects general-purpose algorithms here as an assembly interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Effective Matrix

instance Summand.rep {n : Type*} [DecidableEq n] [Fintype n] [ERep n] :
    ERep (Summand n) :=
  .via fun W => (W.B, W.s)

namespace MumfordTate.E

section
variable {n G : Type*} [DecidableEq n] [Fintype n] [ERep n] [Group G]
variable (ρ : G →* GL n ZHat)

/-- Compute reduced images. -/
def rhoData : ETask :=
  INPUT k : ℕ, ALL [NeZero k],
    FIND l : List (GL n (ZMod k)),
      ∀ A, A ∈ l ↔ ∃ g, GeneralLinearGroup.map (ZHat.mod k) (ρ g) = A

/-- Same, with unbundled matrices. -/
def rhoMatrices : ETask :=
  INPUT k : ℕ, ALL [NeZero k],
    FIND l : List (Matrix n n (ZMod k)), ∀ A, A ∈ l ↔ ∃ g, (ρ g).val.map (ZHat.mod k) = A

/-- Compute (E-span) certificates. -/
def OrbitExact : ETask :=
  INPUT e : n → ℤ, FIND r : Summand n × ℕ, OrbitCert ρ e r.1 r.2

/-- Compute congruence descriptions of the orbit modules from (E-span) certificates. -/
def OrbitCongruences : ETask :=
  INPUT (e : n → ℤ) (W : Summand n) (d : ℕ),
    ALL (_ : OrbitCert ρ e W d) [NeZero d],
      FIND l : List (n → ZMod d),
        ∀ x, x ∈ orbitSpan ρ e ↔ x ∈ W.over ZHat ∧ ZHat.mod d ∘ x ∈ l

/-- Compute finite candidate lists. -/
def OrbitOracle : ETask :=
  INPUT e : n → ℤ, FIND l : List (Summand n × ℕ), ∃ r ∈ l, OrbitCert ρ e r.1 r.2

end

class OracleToolkit : Prop where
  ofMatrices : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (G : Type) [Group G] (ρ : G →* GL n ZHat),
    finData n ⟶ₑ rhoMatrices ρ ⟶ₑ rhoData ρ)
  exactOf : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (G : Type) [Group G] (ρ : G →* GL n ZHat),
    finData n ⟶ₑ rhoData ρ ⟶ₑ OrbitOracle ρ ⟶ₑ OrbitExact ρ)
  congruences : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (G : Type) [Group G] (ρ : G →* GL n ZHat),
    finData n ⟶ₑ rhoData ρ ⟶ₑ OrbitCongruences ρ)
  extract : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (m : Type) [DecidableEq m] [Fintype m] [ERep m]
    (G : Type) [Group G] (ρ : G →* GL n ZHat) (τ : G →* GL m ZHat),
    finData n ⟶ₑ finData m ⟶ₑ
    INPUT (A : Matrix n m ℚ) (B : Matrix m n ℚ),
      ALL (_ : Extract ρ τ A B), rhoData τ ⟶ₑ rhoData ρ)
  sandwich : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
    (m : Type) [DecidableEq m] [Fintype m] [ERep m]
    (G : Type) [Group G] (ρ : G →* GL n ZHat) (τ : G →* GL m ZHat),
    finData n ⟶ₑ finData m ⟶ₑ
    INPUT (A : Matrix n m ℚ) (B : Matrix m n ℚ),
      ALL (_ : Sandwich ρ τ A B), OrbitOracle τ ⟶ₑ OrbitOracle ρ)

end MumfordTate.E
end OAI.NumberTheory.Transcendence
