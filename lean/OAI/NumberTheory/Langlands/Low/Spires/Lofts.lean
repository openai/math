module

public import OAI.NumberTheory.Langlands.Low.Spires.Tower
import OAI.NumberTheory.Langlands.ULPlan.TensorSub

/-!
# Rectangles for passive windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Spires

open CategoryTheory.Langlands

open scoped Ac
open Filter
open scoped Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  [LocalLimitsKit.{0,0}] [WindowLimitsKit.{0,0}]
  {I : Type} (U : UFrame I) {B : I → Cloud} [∀ i, (B i).Central]
  {u : I → Units} (A : ∀ i, System (B i) (u i))

local notation "see" => U.pass B
variable {X Y : (U.brew B).N} {d : ℝ}

local notation "R" => recipe U A
local notation "P" => LocalRecipe.plan R
local notation "F" => zoom U A
local notation "W" => eval F
local notation "S" => stitch U A

private abbrev panel (d : ℝ) (X Y : (U.brew B).N) (i) :=
  (eval (A i).F ((u i).depth d)).mul (see i X) (see i Y)

omit [WindowLimitsKit] in
theorem stitch_box (s : RawCut U A d X) (t : RawCut U A d Y) :
    S (fun i => box (A i).F (s i) (t i)) = box F (S s) (S t) := by
  unfold box stitch
  rw [← (P).sub_tensor (W d X) (W d Y)]
  exact (P).sub_push (W d X ⊗ₒ W d Y) (W d (X ⊗ₒ Y)) (fun i => (panel U A d X Y i).hom) _

omit [WindowLimitsKit] in
private theorem panel_inv (d : ℝ) (X Y : (U.brew B).N) :
    (win d).map ((F).mul X Y).inv =
      (P).map (W d (X ⊗ₒ Y)) (W d X ⊗ₒ W d Y) (fun i => (panel U A d X Y i).inv) := rfl

omit [Brew] [LocalLimitsKit] [WindowLimitsKit] in
private theorem ker (x y z : (R).cat) (s : ∀ i, Sb (x.rep i)) (t : ∀ i, Sb (y.rep i))
    (f : Mor z (x ⋆ₒ y)) :
    (f ≫ₐ ((P).sub x s).proj ⋆ₐ ((P).sub y t).proj).ker =
      (f ≫ₐ (P).proj x s ⋆ₐ (P).proj y t).ker := by
  have h : (((P).subQuotIso x s).hom ⋆ₐ ((P).subQuotIso y t).hom).IsIso :=
    ⟨((P).subQuotIso x s).inv ⋆ₐ ((P).subQuotIso y t).inv, by rw [← sMap_seq]; simp,
      by rw [← sMap_seq]; simp⟩
  rw [← (P).proj_subQuotIso_hom, ← (P).proj_subQuotIso_hom, sMap_seq, ← Mor.seq_assoc,
    h.monic.ker_seq]

private theorem map_winComp :
    (P).map (W d X ⊗ₒ W d Y) (W d X ⋆ₒ W d Y) (fun i => winComp ((u i).depth d) _ _) =
      winComp d (W d X) (W d Y) :=
  (R).map_winComp d (W d X) (W d Y)
    (.of_forall fun i => killed_win _ ((A i).F (see i X)))
    (.of_forall fun i => killed_win _ ((A i).F (see i Y)))

theorem stitch_dualBox (s : RawCut U A d X) (t : RawCut U A d Y) :
    S (fun i => dualBox (A i).F (s i) (t i)) = dualBox F (S s) (S t) := by
  symm
  unfold dualBox stitch
  erw [← Mor.seq_assoc, ker U A (W d X) (W d Y), Mor.seq_assoc, panel_inv,
    ← map_winComp U A (X := X) (Y := Y)]
  unfold ULPlan.proj
  erw [← (R).map_star, ← (P).map_seq, ← (P).map_seq, ← (P).sub_ker]
  rfl

end OAI.NumberTheory.Langlands.Low.Spires
