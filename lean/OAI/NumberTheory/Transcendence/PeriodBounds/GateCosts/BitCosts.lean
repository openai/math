module

public import OAI.NumberTheory.Transcendence.Schanuel.Shear.MatrixUnit
public import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel ComplexGL Shear

def rot (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

def tick (i : Bit) (t : ℝ) (j : Bit) : ℂˣ :=
  Units.mk0 (rot (if j = i then t/2 else -(t/2))) (Complex.exp_ne_zero _)

/-- Two phases decomposing the coefficient on scale d. -/
def Split {Λ : Type} (d : ℝ) (a b : Λ → ℝ) (f : Λ → ℂ) : Prop :=
  ∀ x, f x = (rot (a x) + rot (b x)) * d

/-- Word with length budget (words in the subset and its inverse). -/
inductive Reached {G : Type*} [Group G] (S : Set G) : G → ℝ → Prop
| one : Reached S 1 0
| mem {g} (hg : g ∈ S) : Reached S g 1
| weaken {g p q} (h : Reached S g p) (hpq : p ≤ q) : Reached S g q
| mul {g k p q} (h : Reached S g p) (j : Reached S k q) : Reached S (g*k) (p+q)
| inv {g p} (h : Reached S g p) : Reached S g⁻¹ p

/-- Operation on first bit of three (first two grouped). -/
def aim (g : ComplexGL Bit) : ComplexGL PairIndex := (g.kronecker 1).kronecker 1

def backTick (i : Bit) (t : ℝ) : ComplexGL PairIndex :=
  (1 : ComplexGL Quart).kronecker (diag (tick i t))

/-- Elementary joint and special diagonal gates used in synthesis. -/
def supplies {Λ : Type} (η : ℝ) (a b : Λ → ℝ) : Set (Λ → ComplexGL PairIndex) :=
  insert (fun x => backTick 0 (a x)) <| insert (fun x => backTick 0 (b x)) <|
    Set.range (fun r : OffDiagonal => fun _ => additive r.ne (η : ℂ))

section

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Pairing map by a single swap on Q × Bit. On the four special letters,
exchanges the roles of 'Q' and 'Bit'; others paired with their twin. -/
def pairer (i j : Q) : Equiv.Perm (Q × Bit) :=
  Equiv.swap (i,1) (j,0)

/-- Switch signs outside the two wanted pairs. -/
def signs (i j : Q) : Q × Bit → ℂˣ :=
  fun x => if x.1 = i ∨ x.1 = j ∨ x.2 = 1 then 1 else -1

def together (Q : Type) [Fintype Q] [DecidableEq Q] (w : ℂ) : ComplexGL (Q × Bit) :=
  (1 : ComplexGL Q).kronecker (additive (show (0 : Bit) ≠ 1 by decide) w)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
