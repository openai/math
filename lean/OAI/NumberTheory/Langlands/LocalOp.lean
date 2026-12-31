module

public import OAI.NumberTheory.Langlands.WindowLemmas

public import OAI.NumberTheory.Langlands.DepthOp
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.CategoryTheory.Langlands.FBWin

/-!
# Opposite local models

The opposite category carries the same structure, exchanging the two tensor
products. As elsewhere, `Abel C.op` is arbitrary. See `AbelOp` for an
instance. Taking opposite twice brings back the original tensor structures
definitionally, but not all instances (in particular, not Abel when using AbelOp).

To use the tensor with this variance, `open scoped OAI.NumberTheory.Langlands.WindowOp`. This
makes `SemTensor C.op` use the star product of `C`, deliberately overriding
the usual choice when also `[SemTensor C]`. With the scope open, pay
attention to typeclass inference (particularly if providing instances procedurally).
Avoid using it if also working with another tensor instance or a unital
`Tensor C` on the same C.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac
open Depths

variable {C : Ac}

namespace WindowOp

scoped instance (priority := high) tensor (C : Ac) [StarTensor C] : SemTensor C.op := @SemTensor.op C StarTensor.alt

scoped instance [SemTensor C] : StarTensor C.op := ⟨SemTensor.op⟩

end WindowOp

variable [Abel C] [Abel C.op]

section
variable [Tau C]

/-- Dual formal tower, down via original up. -/
@[instance_reducible] def FB.onOp : AF (FB C).op (FB C.op) where
  obj A := FB.Tower.toFB {
    obj := fun d ↦ (win d A.unop).op
    down := fun h ↦ (up A.unop h).op
    trans := fun h k ↦ congrArg Mor.op (up_trans A.unop h k)
    epic := fun h ↦ (Mor.epic_op _).mpr (monic_up A.unop h)
    exact := fun h ↦ ExactA.op_iff.mpr (exact_up_tau A.unop h)
    prefix_exists := fun h ↦ ⟨(down A.unop h).op, congrArg Mor.op (down_up A.unop h),
      (Mor.monic_op _).mpr (epic_down A.unop h)⟩ }
  map f := mkMor (fun d ↦ ((win d).map f.unop).op)
    (fun h ↦ congrArg Mor.op (up_nat f.unop h).symm)
  map_aid A := ext fun d ↦ congrArg Mor.op ((win d).map_aid A.unop)
  map_seq f g := ext fun d ↦ congrArg Mor.op ((win d).map_seq g.unop f.unop)
  map_add f g := ext fun d ↦ congrArg Mor.op ((win d).map_add f.unop g.unop)

theorem up_onOp (A : FB C) {d d' : ℝ} (h : d ≤ d') :
    up (FB.onOp A.op) h = (down A h).op := by
  apply (epic_down (FB.onOp A.op) h).cancel.mp
  rw [down_up]
  exact congrArg Mor.op (down_up A h).symm
end

variable [TauDepth C] [Measured C] [LocalCore C]

instance : LocalCore C.op where
  Ω := Eval C
  μ := evalLaw C
  ev e := (evlen e).op
  continuous X := continuous_evlen X.unop
  mean X := integral_evlen X.unop
  torsion X := LocalCore.torsion X.unop
  bounded X := by
    obtain ⟨K,h⟩ := bounded_evlen X.unop
    refine ⟨K, fun e t ht ↦ ?_⟩
    have a := h e t ht
    rw [tau_ker, (evlen e).balanced_of_tau.sb_K] at a
    rw [tau_ker, (evlen e).op.balanced_of_tau.sb_K]
    exact ((evlen e).h_op X.unop t).le.trans a

instance [Subsingleton (Eval C)] : Subsingleton (Eval C.op) :=
  inferInstanceAs (Subsingleton (Eval C))

def Eval.unop (e : Eval C.op) : Eval C := e

theorem evlen_op (e : Eval C.op) : evlen e = (evlen e.unop).op := rfl

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

namespace WindowOp

scoped instance : TailTensor C.op where
  rightExact X := (AF.rightExact_op _).mpr (WindowTensor.leftExact X.unop)
  tau_tensor t X Y := congrArg Mor.op (tau_star t X.unop Y.unop)
  profile_tensor e X Y t := by
    rw [evlen_op]
    change (evlen e.unop).op.profile (X.unop ⋆ₒ Y.unop).op t =
      (evlen e.unop).op.profile X.unop.op t * (evlen e.unop).op.profile Y.unop.op t
    rw [Length.profile_op, Length.profile_op, Length.profile_op, profile_star]
  unit := FB.onOp (winUnit C).op
  evlen_unit e := TailTensor.evlen_unit e.unop
  winTail d X := (winPref d X.unop).op
  winTail_epi d X := (Mor.epic_op _).mpr (winPref_mono d X.unop)
  winTail_exact d X := ExactA.op_iff.mpr (winPref_exact d X.unop)
  winTail_nat d _ _ f := congrArg Mor.op (winPref_nat d f.unop)
  winTail_down h X := congrArg Mor.op (up_winPref h X.unop)
  winTail_triangle d X Y := by
    suffices (sAssoc X.unop (win d (winUnit C)) Y.unop).inv ≫ₐ
        winPref d X.unop ▷ₛ Y.unop =
      X.unop ◁ₛ ((sBraid _ _).inv ≫ₐ winPref d Y.unop) from congrArg Mor.op this
    rw [winPref_triangle, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
    have e : ∀ X Y : C, (sBraid X Y).inv = (sBraid Y X).hom :=
      @tBraid_inv C StarTensor.alt
    rw [e]

scoped instance : WindowTensor C.op where
  leftExact X := (AF.leftExact_op _).mpr (TailTensor.rightExact X.unop)
  tau_star t X Y := congrArg Mor.op (tau_tensor t X.unop Y.unop)
  profile_star e X Y t := by
    rw [evlen_op]
    change (evlen e.unop).op.profile (X.unop ⊗ₒ Y.unop).op t =
      (evlen e.unop).op.profile X.unop.op t * (evlen e.unop).op.profile Y.unop.op t
    rw [Length.profile_op, Length.profile_op, Length.profile_op, profile_tensor]
  winPref d X := (winTail d X.unop).op
  winPref_mono d X := (Mor.monic_op _).mpr (winTail_epi d X.unop)
  winPref_exact d X := ExactA.op_iff.mpr (winTail_exact d X.unop)
  winPref_nat d _ _ f := congrArg Mor.op (winTail_nat d f.unop)
  up_winPref h X := by
    change X ◁ₛ up (FB.onOp (winUnit C).op) h ≫ₐ _ = _
    rw [up_onOp]
    exact congrArg Mor.op (winTail_down h X.unop)
  winPref_triangle d X Y := by
    suffices winTail d X.unop ▷ₐ Y.unop =
      X.unop ◁ₐ (winTail d Y.unop ≫ₐ (tBraid _ _).inv) ≫ₐ
        (tAssoc X.unop (win d (winUnit C)) Y.unop).inv from congrArg Mor.op this
    rw [tBraid_inv, ← winTail_triangle, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  winComp d X Y := (winComp d X.unop Y.unop).op
  winComp_nat hx hy hx' hy' f g := congrArg Mor.op
    (winComp_nat (u hx') (u hy') (u hx) (u hy) f.unop g.unop).symm
  winComp_braid hx hy := congrArg Mor.op (winComp_braid_inv (u hx) (u hy))
  winComp_assoc hx hy hz := congrArg Mor.op (winComp_assoc_inv (u hx) (u hy) (u hz))
  winComp_unit hx := by erw [← Mor.seq_assoc]; exact congrArg Mor.op (winComp_unit (u hx))
  winComp_subdivide h hx hy hy' p i hp hi hpi := by
    rw [← Mor.seq_assoc]
    exact congrArg Mor.op (winComp_subdivide h (u hx) (u hy) (u hy')
      ((Mor.epic_unop i).mpr hi) ((Mor.monic_unop p).mpr hp) (congrArg Mor.unop hpi))
  winComp_image e d X Y hd hx hy := by
    rw [evlen_op]
    change (evlen e.unop).op.rk _ =
      ∫ t in (0:ℝ)..d, (evlen e.unop).op.profile X.unop.op (d-t) *
        (evlen e.unop).op.profile Y.unop.op t
    rw [Length.profile_op, Length.profile_op, Length.rk_op]
    exact winComp_image _ hd (u hx) (u hy)
where
  u {d : ℝ} {X : C.op} (hx : Killed d X) : Killed d X.unop := (killed_unop _ _).mpr hx

end WindowOp
end OAI.NumberTheory.Langlands
