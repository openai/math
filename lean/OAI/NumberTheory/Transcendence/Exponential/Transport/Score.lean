module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive

/-!
# Transport comparison via a sensor

The pure transfer part of the core. This is an interface; see `NoPlay` at the
end. By extracting enough copies of a single translation protocol at the reference
embedding, we get an obstruction to localizing the terminal commands on too few
pieces. The number of pieces, and all the port sizes, can be bounded by fixed powers
of the growing base. We count pieces implicitly via the number of **copies** in
each piece.

Commands are matrices acting on a state `H`. A single "score" is a table giving a
list of commands to play for each possible payload.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Filter Matrix MatrixApprox

variable {p : ℕ} [Fact p.Prime] {ℓ : Nat.Primes}

namespace Scale
variable (S : Scale ℓ)

/-- Payload width. Here `D` is a slack exponent we can afford to lose due to tiles. -/
def width (D : ℕ) : ℕ := S.s ^ (S.L - D)

instance (D : ℕ) : NeZero (S.width D) := ⟨(pow_pos S.s_pos _).ne'⟩

/-- Central register, one for each cell. -/
abbrev Grid (Cell ι : Type) := Cell → ι → ZMod S.N

/-- Payload set. -/
abbrev Payload (Cell ι : Type) (D : ℕ) := Cell → ι → ZMod (S.width D)

/-- Displacement in grid coordinates. -/
def displace {Cell ι : Type} {D : ℕ} (x : S.Payload Cell ι D) : S.Grid Cell ι :=
  fun i j => ((x i j).val : ZMod S.N)

end Scale

variable {H cmd U J P : Type}
variable [DecidableEq H] [Fintype H]

/-- Multiple copies of one translation. -/
def shiftMatrix (U : Type) [DecidableEq U] {G : Type} [DecidableEq G] [Add G] (x : G) :
    Matrix (U × G) (U × G) ℂ :=
  of fun j i => if j = (i.1, i.2 + x) then 1 else 0

/-- Preserves cell-label, acts only on U depending on cell. -/
def Mux [DecidableEq P] (A : Matrix (U × J × P) (U × J × P) ℂ) : Prop :=
  ∀ u' j' u j, ∃ z : ℂ, (z ≠ 0 → j' = j) ∧
    ∀ i' i, A (u', j', i') (u, j, i) = if i' = i then z else 0

/-- Joint height of a table. -/
def tableHeight (A : cmd → Matrix H H qbar) : ℝ :=
  Arith.affineHeight (fun x : cmd × H × H => A x.1 x.2.1 x.2.2)

namespace Score

/-- Error rank tolerance per command. -/
def err (t : ℕ) (ε : ℝ) (H : Type) [Fintype H] : ℝ :=
  ε / (t + 1) * Fintype.card H

/-- At the reference comparison there is a nearby well-conditioned realization
giving access to all payloads as translations. `t` bounds score length; `e` bounds
the exponent for auxiliary space. `g` has columns indexed by grid/aux labels,
i.e. decoding uses its inverse. -/
def Reference (S : Scale ℓ) (Cell ι : Type)
    [DecidableEq Cell] [Fintype Cell] [DecidableEq ι] [Fintype ι]
    (D e t : ℕ) (ε : ℝ) (A : cmd → Matrix H H qbar) : Prop :=
  ∃ T : cmd → Matrix H H ℂ,
    (∀ i, Near (err t ε H) (-((S.s : ℝ) ^ (S.B - 1))) ((A i).map qbar.val) (T i)) ∧
    (∀ i, MatSmall ((S.s : ℝ) ^ (S.B - 2)) (T i)) ∧
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (g : Coord H (U × S.Grid Cell ι) ℂ),
      Fintype.card U ≤ S.s ^ e ∧
      g.Small ((S.s : ℝ) ^ (S.B - 2)) ∧
      ∀ x : S.Payload Cell ι D,
        ∃ w : List cmd, w.length ≤ t ∧
          LowRank (ε * Fintype.card H)
            (g.symm.change g.symm (w.map T).prod - shiftMatrix U (S.displace x))

/-- Terminal mux localization after unrestricted basis change.
`save` bounds the exponent **from below** for the number of copies. -/
def Terminal (S : Scale ℓ) (e save t : ℕ) (ε : ℝ)
    (σ : qbar →+* ℂ) (A : cmd → Matrix H H qbar) : Prop :=
  ∃ (U J P : Type) (_ : Fintype U) (_ : Fintype J) (_ : Fintype P)
    (_ : DecidableEq P) (g : Coord H (U × J × P) ℂ),
    Fintype.card U ≤ S.s ^ e ∧ S.s ^ save ≤ Fintype.card P ∧
      ∀ i, ∃ T,
        Near (err t ε H) (-((S.s : ℝ) ^ (S.B + 12))) ((A i).map σ) T ∧
        Mux (g.symm.change g.symm T)

/-- A bridge to terminal realizations. No bound needed for basis costs. -/
def Bridges (S : Scale ℓ) (e save t : ℕ) (ε : ℝ) (F : IntermediateField ℚ ℂ)
    (ρ : qbar →+* ℂ_[p]) (A : cmd → Matrix H H qbar) : Prop :=
  ∀ δ : GK F, ∃ (A' : cmd → Matrix H H qbar) (g : Coord H H ℂ_[p]),
    tableHeight A' ≤ (S.s : ℝ) ^ (S.B + 11) ∧
    (∀ i, Near (err t ε H) (-((S.s : ℝ) ^ (S.B + 3)))
      ((A i).map (leftEmb ρ δ)) (g.change g ((A' i).map ρ))) ∧
    (∀ σ : GK F, Terminal S e save t ε (rightEmb σ) A')

end Score

/-- Existence of an arithmetic protocol. -/
def Play (ρ : qbar →+* ℂ_[p]) (S : Scale ℓ) (Cell ι : Type)
    [DecidableEq Cell] [Fintype Cell] [DecidableEq ι] [Fintype ι]
    (D e save t : ℕ) (ε : ℝ) (F : IntermediateField ℚ ℂ) : Prop :=
  ∃ (H cmd : Type) (_ : DecidableEq H) (_ : Fintype H) (_ : Nonempty H) (_ : Finite cmd)
    (A : cmd → Matrix H H qbar),
    tableHeight A ≤ (S.s : ℝ) ^ (S.B + 2) ∧
    Score.Reference S Cell ι D e t ε A ∧
    Score.Bridges S e save t ε F ρ A

/-- Transfer obstruction. -/
def NoPlay : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : qbar →+* ℂ_[p]) (ℓ : Nat.Primes)
    (Cell ι : Type) [DecidableEq Cell] [Fintype Cell] [DecidableEq ι] [Fintype ι]
    (a B L D e save : ℕ),
    3 ≤ B → 0 < D → D < L →
    save ≤ L * (Fintype.card Cell * Fintype.card ι) →
    D * (Fintype.card Cell * Fintype.card ι) + 3 * e < save →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (t : ℕ) (F : IntermediateField ℚ ℂ) [NumberField F], ∀ᶠ k in atTop,
        ¬ Play ρ (⟨a, B, L, k⟩ : Scale ℓ) Cell ι D e save t ε F

end OAI.NumberTheory.Transcendence.Exponential.Transport
