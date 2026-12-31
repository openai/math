module

public import OAI.NumberTheory.Langlands.EN.RackLantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.EN.EntropyPull
import OAI.NumberTheory.Langlands.Row.FBLMSCellOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.RackLantern

variable {K L : LabelKit} {G : Geo K} {C : Ac} [Tensor C] [Rows C] {S : LMS C}

def pull (r : RackLantern G S) (f : KitFun L K) : RackLantern (G.pull f) S where
  row A := r.row (f A)
  draw x := r.draw (repeated x)
  iso e := r.iso (f.gate e)
  zip A B := (r.zip _ _).trans (r.iso (f.mul A B))
  dist_draw _ _ := r.dist_draw ..
  zero A := r.zero (f A)
  push e x := by rw [repeated_push, r.push]
  tens x y := by rw [repeated_tens, r.push, r.tens, S.act_trans]

end OAI.NumberTheory.Langlands.EN.RackLantern

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good

open CategoryTheory.Langlands
open EN FB

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)} {a : Vocal R G}

lemma lantern_dim (h : a.Good) {A} (ha : Active (R.wire A)) : ha.row.dim = 1 :=
  (len_gen _).symm.trans (h.length A)

lemma lantern_active [Subsingleton (Eval C)] (h : a.Good) (A) : Active (R.wire A) := by
  apply active_of_pos
  rw [← len_gen]
  exact zero_lt_one.trans_eq (h.length A).symm

variable [LMS.CompletionTheory.{0}]

def mkLantern (h : a.Good) (ha : ∀ A, Active (R.wire A)) :
    RackLantern G (system C) where
  row A := (ha A).row
  draw {A} x := (ha A).row.asCell.symm (a.draw x)
  iso e := ⟨R.gate e, rfl⟩
  zip A B := ⟨R.tensIso A B, rfl⟩
  dist_draw {A} x y := by
    let L := (ha A).row
    have k (u v : system C L) : dist (L.asCell u) (L.asCell v) = dist u v := by
      simp [L.dist_asCell,L,h.lantern_dim]
    rw [← k, L.asCell.apply_symm_apply, L.asCell.apply_symm_apply]
    exact (h.isometry A).dist_eq x y
  zero A := by rw [h.cold, Homeomorph.symm_apply_eq, Row.asCell_zero]
  push {A B} e x := by
    rw [Homeomorph.symm_apply_eq]
    ext : 1
    rw [Row.val_asCell_act, Homeomorph.apply_symm_apply, h.gate, R.fiber_gate]
  tens {A B} x y := by
    rw [Homeomorph.symm_apply_eq]
    ext : 1
    rw [Row.val_asCell_act, Row.val_asCell_mul, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply, h.tens, R.fiber_tensIso]

abbrev lantern [Subsingleton (Eval C)] (h : a.Good) :=
  h.mkLantern h.lantern_active

end OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good
