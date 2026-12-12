module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Scan
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction

/-!
# Reading an innovation call

*Arithmetic estimates* §13, `eq:K6` and `eq:K5call`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Window ShiftedLattice Circuit Matrix Classical

variable {P : ℕ}

/-- Coordinates of window p in the ordered modes (`Fin (P*m)`). -/
def present (p : Fin P) (m : ℕ) : Set (Fin (P*m)) :=
  Set.range (port p m)

/-- Coordinates strictly after this window: tail minus window. -/
def later (p : Fin P) (m : ℕ) : Set (Fin (P*m)) :=
  Set.range (seat p m) \ present p m

variable {ι : Type} {W : Env ι} [NeZero P]
  {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- Orthogonal projection along the mode register onto coordinates in s. -/
def maskModes (s : ∀ i, Set (Fin (P * m i))) (X : Reg ι) :
    Mats ((belt P m).prod X).toFrame ((belt P m).prod X).toFrame :=
  fun i ↦ diagonal (fun j ↦ if j.1 ∈ s i then 1 else 0)

section
variable [Sound] [HasCellAction] {X : ThermalReg W.thermalScale}

/-- Repeat a cell in direct sum (the register goes on the left,
as throughout our development). -/
def copies (J : Reg ι) (x : Cell W X) : Cell W ((J.post W).prod X) :=
  cellO W (J.post W) ⊠ x

variable (p : Fin P) (A G D : Cell W (beltP P m ◇ X))

/-- A plus the future projection of G, the upper bound (typically
itself a repetition). -/
def fill :=
  G.val.merge A.val (maskModes (fun i ↦ later p (m i)) X.toReg)

/-- Same, plus the present projection of D. -/
def fillMore :=
  D.val.merge (fill p A G) (maskModes (fun i ↦ present p (m i)) X.toReg)

end

/-- Difference of volumes per dimension is **exactly** the dimension fraction
times the call, as a finite real. No boundedness conditions except `A ≤ G`
and reference is a repetition before shifting. In `call x y t`, the
gain of shifting **y** by **-t** and adjoining to x (equivalent idiom:
shift x up by t, then adjoin y). -/
def Filling [Sound] [HasCellAction] : Prop :=
  ∀ {ι : Type} {W : Env ι} {P : ℕ} [NeZero P]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {X : ThermalReg W.thermalScale}
    (p : Fin P) (A G : Cell W (beltP P m ◇ X)) (_ : A ≤ G)
    (D : Cell W X) (v : ℝ),
    vol (fillMore p A G (shift (copies (belt P m) D) v)) - vol (fill p A G) =
      liftH (call (scan p A) (copies (rack m) D) (-v) / P)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
