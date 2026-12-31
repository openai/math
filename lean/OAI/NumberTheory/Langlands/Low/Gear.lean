module

public import OAI.NumberTheory.Langlands.LatticeModifications.LowGadget
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.CategoryTheory.Langlands.LocalProfileTensor
import OAI.CategoryTheory.Langlands.TailTensorLength
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passive gears at actual windows

With scalar length theory, right-exact (tail) product of windows. Ambient
wires evaluate as formal bundles. At each positive width this gives an
algebraic gadget, hence also a porthole.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

variable {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    (F : TFun N (FB C))

/-- Wires evaluated at one width. -/
@[instance_reducible] def eval (d : ℝ) : STFun N C where
  toAF := F.toAF.seq (win d)
  mul X Y := (win d).iso (F.mul X Y)
  mul_nat f g := congrArg ((win d).map) (F.mul_nat f g)
  assoc X Y Z := congrArg ((win d).map) (F.assoc X Y Z)
  braid X Y := congrArg ((win d).map) (F.braid X Y)

/-- Rank on wires at this model. -/
def rank (X : N) : ℝ := len C (win 1 (F X))

theorem len_eval (d : ℝ) (X : N) :
    len C (eval F d X) = max d 0 * rank F X :=
  (len C).win_eq (F X) d

variable [Subsingleton (Eval C)]

theorem isRank : Spigot.IsRank (rank F) where
  nonneg _ := (len C).nonneg _
  iso e := (len C).iso ((eval F 1).iso e)
  bip X Y := ((len C).iso ((eval F 1).bipIso X Y)).trans ((len C).bip ..)
  tensor X Y := by
    obtain ⟨e⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (evalLaw C)
    refine ((len C).iso ((eval F 1).mul X Y).symm).trans ?_
    rw [rank, rank, ← evlen_eq_scalar e]
    exact evlen_win_tensor e (F X) (killed_win 1 (F Y))

theorem rank_unit : rank F (tUnit N) = 1 := by
  obtain ⟨e⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (evalLaw C)
  rw [rank, ← evlen_eq_scalar e]
  exact ((evlen e).iso ((win 1).iso F.unit.symm)).trans (TailTensor.evlen_unit e)

variable {d : ℝ}

/-- Algebraic gadget. -/
@[instance_reducible] def gadget (hd : 0 < d) : Gadget N C where
  rank := rank F
  isRank := isRank F
  unit_rank := rank_unit F
  W := d
  pos := hd
  ev := eval F d
  killed X := killed_win _ (F X)
  h X := by exact (len C).h_win (F X) d

/-- Actual gear. -/
@[instance_reducible] def gear (hd : 0 < d) : Mirror.Gear where
  N := N
  C := C
  g := gadget F hd

/-- Viewing passive cuts. -/
@[instance_reducible] def port (hd : 0 < d) : Porthole (eval F d).toAF :=
  (gadget F hd).c.port

theorem port_rank (hd : 0 < d) (X : N) :
    (port F hd).rank X = rank F X :=
  (gadget F hd).c.port_rank X

theorem port_cyl (hd : 0 < d) {X : N} (A : Sb (win d (F X))) (Y : N) :
    (port F hd).cyl Y A = ((win d).map (F.mul X Y).hom).push (A.tensor ⊤) := rfl

theorem quiet (hd : 0 < d) : (port F hd).ten.Quiet :=
  (gadget F hd).quiet

end OAI.NumberTheory.Langlands.Low
