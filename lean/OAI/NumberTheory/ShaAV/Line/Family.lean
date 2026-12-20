module
public import OAI.NumberTheory.ShaAV.Line.Product

/-!
# Rows and columns

Terminology for the seesaw and cube proofs. Given a line on `X × Y`, a "row" lives
on `X` and a "column" lives on `Y`.
-/

@[expose] public section
noncomputable section

namespace SAV.PV.Line

variable (X Y : PV)

/-- Restriction to `X × {y}`. -/
abbrev row (y : Y) : (X.prod Y).Line →* X.Line :=
  X.pull (X.prod Y) (fun x => (x, y))

/-- Restriction to `{x} × Y`. -/
abbrev col (x : X) : (X.prod Y).Line →* Y.Line :=
  Y.pull (X.prod Y) (fun y => (x, y))

/-- Constant family, pulled back along the first projection. -/
abbrev constFam : X.Line →* (X.prod Y).Line :=
  (X.prod Y).pull X Prod.fst

lemma row_reg (y : Y) : X.Reg (X.prod Y) (fun x => (x, y)) :=
  (Reg.id X).pair (Reg.const X Y y)

lemma col_reg (x : X) : Y.Reg (X.prod Y) (fun y => (x, y)) :=
  (Reg.const Y X x).pair (Reg.id Y)

lemma row_constFam (y : Y) (M : X.Line) :
    row X Y y (constFam X Y M) = M := by
  unfold row constFam
  rw [← pull_comp (X.reg_fst Y) (row_reg X Y y)]
  exact X.pull_id _

lemma col_constFam (x : X) (M : X.Line) :
    col X Y x (constFam X Y M) = 1 := by
  unfold col constFam
  rw [← pull_comp (X.reg_fst Y) (col_reg X Y x)]
  exact Y.pull_const _ _ _

variable {X Y} {L : (X.prod Y).Line} {s : X.prod Y → ℂ}

lemma row_mem (hs : s ∈ L.Γ) (y : Y) :
    (fun x => s (x, y)) ∈ (row X Y y L).Γ :=
  comp_mem hs (row_reg X Y y)

lemma RegAt.row {x : X} {y : Y} (hs : L.RegAt (x, y) s) :
    (Line.row X Y y L).RegAt x (fun a => s (a, y)) :=
  RegAt.comp (row_reg X Y y) hs

lemma RegAt.col {x : X} {y : Y} (hs : L.RegAt (x, y) s) :
    (Line.col X Y x L).RegAt y (fun b => s (x, b)) :=
  RegAt.comp (col_reg X Y x) hs

lemma constFam_mem {M : X.Line} {f : X → ℂ} (hf : f ∈ M.Γ) :
    (fun p => f p.1) ∈ (constFam X Y M).Γ :=
  comp_mem hf (X.reg_fst Y)

end SAV.PV.Line
