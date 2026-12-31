module

public import OAI.NumberTheory.Langlands.Low.Gear
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TailTensorBasic

/-!
# Actual cylinder coherence in the tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)]
    (F : TFun N (FB C)) {c d : ℝ} {X : N} (hd : 0 < d)

theorem wr_tau (s) (X Y) :
    (port F hd).active.wr (tau s ((eval F d) X)) Y = tau s ((eval F d) (X ⊗ₒ Y)) := by
  apply ((eval F d).mul X Y).hom_epic.cancel.mp
  refine ((gadget F hd).mul_wr _ _).trans ?_
  erw [← tau_tensor_right, tau_nat]
  rfl

theorem cyl_push (hc : 0 < c) (le : c ≤ d) (Y) (p : Sb (win d (F X))) :
    (port F hc).cyl Y ((down (F X) le).push p) =
      (down (F (X ⊗ₒ Y)) le).push ((port F hd).cyl Y p) := by
  have h : down (F X ⊗ₒ F Y) le = down (F X) le ⊗ₐ down (F Y) le := rfl
  erw [port_cyl, port_cyl, ← Mor.seq_push, ← down_nat, Mor.seq_push,
    h, Sb.push_tensor, Mor.push_top, (epic_down _ _).range]

theorem cyl_ker (le : c ≤ d) (X Y) :
    (port F hd).cyl Y (down (F X) le).ker = (down (F (X ⊗ₒ Y)) le).ker := by
  rw [← (exact_tau_down _ _).range, ← (exact_tau_down _ _).range, ← Mor.push_top]
  refine ((port F hd).ten.cyl_push (X := X) _ Y ⊤).trans ?_
  have top : (port F hd).ten.cylSb (X := X) Y ⊤ = ⊤ := (port F hd).ten.cyl_top _
  erw [top, wr_tau, Mor.push_top]
  rfl

theorem cyl_pull (hc : 0 < c) (le : c ≤ d) (Y) (p : Sb (win c (F X))) :
    (port F hd).cyl Y ((down (F X) le).pull p) =
      (down (F (X ⊗ₒ Y)) le).pull ((port F hc).cyl Y p) := by
  rw [← (epic_down _ le).push_pull p, cyl_push F hd, Mor.pull_push, Mor.pull_push]
  refine ((port F hd).ten.cyl_sup ..).trans ?_
  exact congrArg₂ _ rfl (cyl_ker F hd ..)

abbrev lcyl (hd : 0 < d) (E) (p : Sb (win d (F X))) : Sb (win d (F (E ⊗ₒ X))) :=
  (port F hd).ten.lcyl E p

private theorem lc (E) (p : Sb (win d (F X))) :
    lcyl F hd E p = ((win d).map (F.map (tBraid X E).hom)).push ((port F hd).cyl E p) :=
  rfl

private theorem lc' (E) (p : Sb (win d (F X))) :
    lcyl F hd E p = ((win d).map (F.map (tBraid X E).inv)).pull ((port F hd).cyl E p) :=
  ((eval F d).iso (tBraid X E)).push_eq_pull _

theorem lcyl_push (hc : 0 < c) (le : c ≤ d) (E) (p : Sb (win d (F X))) :
    lcyl F hc E ((down (F X) le).push p) =
      (down (F (E ⊗ₒ X)) le).push (lcyl F hd E p) := by
  rw [lc, lc, cyl_push F hd, ← Mor.seq_push, down_nat, Mor.seq_push]

theorem lcyl_pull (hc : 0 < c) (le : c ≤ d) (E) (p : Sb (win c (F X))) :
    lcyl F hd E ((down (F X) le).pull p) =
      (down (F (E ⊗ₒ X)) le).pull (lcyl F hc E p) := by
  rw [lc', lc', cyl_pull F hd hc, ← Mor.seq_pull, ← down_nat, Mor.seq_pull]

variable {M : Ac.{0}} (A : AF M N)

/-- Graph in the passive port after any fixed prefix of wires. -/
abbrev tg (d s : ℝ) (X : M) : Sb (win d (F (A (bip X X)))) :=
  (A.seq (eval F d).toAF).graphSb (X := X) (Y := X) (tau s _)

theorem cyl_tg (s) (X : M) (E) :
    (port F hd).cyl E (tg F A d s X) = tg F (A.seq (tRight E)) d s X := by
  refine (((port F hd).ten.cylWireHom E).wireSb_graph_seq A (U := X) (V := X) (tau s _)).trans ?_
  exact congrArg (((A.seq (tRight E)).seq (eval F d).toAF).graphSb (X := X) (Y := X))
    (wr_tau F hd s _ E)

omit [Subsingleton (Eval C)] in
theorem tg_natural (s : ℝ) (X : M) {B : AF M N} (α : AT A B)
    (e : ((eval F d).map (α.app X)).Epic) :
    ((eval F d).map (α.app (bip X X))).push (tg F A d s X) = tg F B d s X := by
  let t : AT (A.seq (eval F d).toAF) (B.seq (eval F d).toAF) :=
    { app := fun x => (eval F d).map (α.app x)
      natural := fun g => by
        rw [AF.seq_map, AF.seq_map, ← AF.map_seq, ← AF.map_seq, α.natural] }
  exact t.graphSb_eq _ _ e (tau_nat _ _).symm

theorem lcyl_tg (s) (X : M) (E) :
    lcyl F hd E (tg F A d s X) = tg F (A.seq (tLeft E)) d s X := by
  rw [lc, cyl_tg]
  let t : AT (A.seq (tRight E)) (A.seq (tLeft E)) :=
    ⟨fun x => (tBraid (A x) E).hom, fun g => tBraid_nat (A.map g) (aid E)⟩
  exact tg_natural F _ _ _ t ((eval F d).iso (tBraid (A X) E)).hom_epic

end OAI.NumberTheory.Langlands.Low
