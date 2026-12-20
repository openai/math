/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Stencil
public import OAI.NumberTheory.RankCircuits.Igneous.Packet
public import OAI.NumberTheory.RankCircuits.HGridArray

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA EC

namespace Igneous

namespace Rack

variable {E : Env} {r : Rack} {j : EC.Job E}

abbrev ToneSpace (r : Rack) (j : EC.Job E) := r.Tile × r.Registry j

abbrev Rod (r : Rack) (j : EC.Job E) := r.ToneSpace j → Grid j.d

abbrev Cols (r : Rack) := r.Tile → r.Col → ℤ

abbrev Cord (r : Rack) := r.Tile → r.Axis → ℤ

open Classical in
def insertCord (a : r.Row) (v : r.Cols) : r.Cord :=
  fun b x => if x.1 = a then v b x.2 else 0

def recall (v : r.Cord) : r.Rod j :=
  fun x => ∑ i, v x.1 i • x.2 i

def oneRow (a : r.Row) (v : r.Cols) : r.Rod j :=
  recall (insertCord a v)

theorem oneRow_apply (a : r.Row) (v : r.Cols) (x : r.ToneSpace j) :
    oneRow a v x = ∑ i, v x.1 i • x.2 (a, i) := by
  classical
  rw [oneRow, recall, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [insertCord,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Spatial shift vector. -/
def strikeCord (v : r.Cord) (z : Grid j.d) (b : r.Tile) : r.Registry j :=
  fun i => v b i • z

end Rack

abbrev ToneSpace (E : Env) := Tile ×ᵢ Registry E

end Igneous

namespace Harp

open Igneous

-- Two-index vectors (e.g. `Cols` row co-vectors and `Cord` all)
section
variable {I J : Obj} {R S : Type}
scoped instance [Zero R] : Zero (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨★(0)⟩
scoped instance [Add R] : Add (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun x y => ★(x+y)⟩
scoped instance [Sub R] : Sub (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun x y => ★(x-y)⟩
scoped instance [Neg R] : Neg (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun x => ★(-x)⟩
scoped instance [SMul S R] : SMul (Hy S) (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun a x => ★(a • x)⟩
end

abbrev Rod (E : Env) := ToneSpace E ⟶ᵢ GridM E

abbrev Cord := Tile ⟶ᵢ Axis ⟶ᵢ ℤˢ

variable (E : Env)

@[internal] def recall (v : Cord) : Rod E :=
  ★(Rack.recall v)

@[internal] def insertCord (r : Row) (v : Cols) : Cord :=
  ★(Rack.insertCord r v)

@[internal] def oneRow (r : Row) (v : Cols) : Rod E :=
  recall E (insertCord r v)

@[internal] def Stencil.rod (r : Row) (s : Stencil) : Rod E :=
  oneRow E r (Stencil.vec s)

@[internal] def peg (r : Row) (i : Col) : Rod E :=
  ★(fun x => x.2 (r,i))

@[internal] def strikeCord {E : Env} (v : Cord) (z : GridM E) : Tile ⟶ᵢ Registry E :=
  ★(Rack.strikeCord v z)

theorem strikeCord_apply {E : Env} (v : Cord) (z : GridM E) (b i) :
    strikeCord v z b i = v b i • z := by standardize; rfl

@[simp] theorem recall_zero : recall E 0 = 0 := by
  standardize; funext; simp only [Rack.recall,Pi.zero_apply,zero_smul,Finset.sum_const_zero]

theorem recall_add (v w : Cord) :
    recall E (v+w) = recall E v + recall E w := by
  standardize; funext; simp only [Rack.recall,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem recall_smul (a : ℤˢ) (v : Cord) : recall E (a • v) = a • recall E v := by
  standardize; funext; simp only [Rack.recall,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

@[simp] theorem Stencil.axis_rod (r : Row) (i : Col) :
    rod E r (axis i) = peg E r i := by
  standardize
  funext x
  change Rack.oneRow _ _ x = _
  simp only [Rack.oneRow_apply,Pi.single_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Harp
end OAI.NumberTheory.RankCircuits
