module

public import OAI.NumberTheory.Langlands.LMS.Stage.Slice
public import OAI.NumberTheory.Langlands.FourShuffles
public import OAI.NumberTheory.Langlands.EntropyGate
public import OAI.NumberTheory.Langlands.EN.SwapDefs
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Plot wiring

Interpreting states over two registers in the product of corresponding
rows. Four-register computations with shuffle and swap use coherence
of the register functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}
  {a : S.Anchor K} {R : Slice a}

namespace Plot

variable (M : Plot R)

variable (p : RefSite V) {D E : Lab K}

def scatter (x : State (M.W.geo p) (A.prod B)) :
    S.sys p (a.reg.row A * a.reg.row B) :=
  (S.sys p).act (a.reg.mulIso A B).symm (M.map p x)

theorem centered_scatter (x : State (M.W.geo p) (A.prod B)) :
    (S.sys p).Centered (M.scatter p x) :=
  (M.centered p x).act _

theorem act_scatter (x : State (M.W.geo p) (A.prod B)) :
    (S.sys p).act (a.reg.mulIso A B) (M.scatter p x) = M.map p x :=
  (S.sys p).act_act_symm ..

theorem dist_scatter (x y : State (M.W.geo p) (A.prod B)) :
    dist (M.scatter p x) (M.scatter p y) = dist x y := by
  rw [scatter, scatter, (S.sys p).dist_act, M.dist_map]

theorem scatter_tens (x : State (M.W.geo p) A) (y : State (M.W.geo p) B) :
    M.scatter p (x ⊗ₑ y) = (S.sys p).mul (M.map p x) (M.map p y) := by
  rw [scatter, M.map_tens, regMul, (S.sys p).act_symm_act]

theorem scatter_shuffle
    (x : State (M.W.geo p) (A.prod B))
    (y : State (M.W.geo p) (D.prod E)) :
    M.scatter p (push (.shuffle A B D E) (x ⊗ₑ y)) =
      (S.sys p).act ((a.reg.mulIso A D).mul (a.reg.mulIso B E))
        ((S.sys p).act (.four ..) ((S.sys p).mul (M.scatter p x) (M.scatter p y))) := by
  apply (S.sys p).act_injective (a.reg.mulIso (A.prod D) (B.prod E))
  rw [M.act_scatter, ← (S.sys p).act_trans, ← (S.sys p).act_trans]
  erw [a.reg.rep4_align A B D E]
  rw [(S.sys p).act_trans, (S.sys p).act_trans, (S.sys p).act_mul,
    M.act_scatter, M.act_scatter, M.map_push, M.map_tens]
  rfl

private theorem swap_wire (A B : Lab K) :
    let i := a.reg.mulIso A B
    let e := (i.mul i).trans (a.reg.mulIso (A.prod B) (A.prod B))
    (Row.Iso.swapLeft ..).trans e = e.trans (a.reg.iso (swapFirst A B)) := by
  have h := a.reg.align_mix4 (a.reg.root A) (a.reg.root B) (a.reg.root A) (a.reg.root B)
  have k := a.reg.align_braid (a.reg.root A) (a.reg.root A)
  simp only [SGFun.graft_root] at h k
  exact h.seq ((k.tensor (a.reg.align_id _)).seq h.inv)

theorem dist_swap_scatter (x : State (M.W.geo p) (A.prod B)) :
    let z := (S.sys p).mul (M.scatter p x) (M.scatter p x)
    dist z ((S.sys p).act (.swapLeft ..) z) =
      dist (x ⊗ₑ x) (push (swapFirst A B) (x ⊗ₑ x)) := by
  intro z
  let i := a.reg.mulIso A B
  let e := (i.mul i).trans (a.reg.mulIso (A.prod B) (A.prod B))
  have he : (S.sys p).act e z = M.map p (x ⊗ₑ x) := by
    unfold z e i
    rw [(S.sys p).act_trans, (S.sys p).act_mul, M.act_scatter, M.map_tens, regMul]
  have hw : (Row.Iso.swapLeft ..).trans e = e.trans (a.reg.iso (swapFirst A B)) :=
    swap_wire (a := a) A B
  rw [← (S.sys p).dist_act e, ← (S.sys p).act_trans, hw, (S.sys p).act_trans e,
    he, ← M.map_push, M.dist_map]

end Plot
end OAI.NumberTheory.Langlands.LMS.Stage
