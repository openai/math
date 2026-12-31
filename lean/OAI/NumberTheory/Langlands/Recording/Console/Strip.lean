module

public import OAI.NumberTheory.Langlands.Recording.Console.Splice
public import OAI.NumberTheory.Langlands.Recording.Console.Socket
public import OAI.NumberTheory.Langlands.BiproData.BiproMatrix

/-! A duplication strip. One-sided amplification. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

structure Strip {I : Type} {C : Ac.{0}} (A : Room I C) (J : Type) where
  data : ∀ i, BiproData (fun _ : J => A.left i)

namespace Strip

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C} {J : Type} (s : Strip A J)

abbrev rack := A.copies s.data

omit [Tensor C] in
def standard (A : Room I C) (J : Type) [Finite J] : Strip A J :=
  ⟨fun _ => biproData _⟩

def inc (k : J) : A.Arr s.rack := fun i _ => (s.data i).incl k ▷ₐ _

def out (k : J) : s.rack.Arr A := fun i _ => (s.data i).proj k ▷ₐ _

def cell (f : s.rack.End) (r c : J) : A.End := s.inc c ≫ₛ f ≫ₛ s.out r

def unit (r c : J) : s.rack.End := s.out c ≫ₛ s.inc r

theorem local_unit (r c) : Local (s.unit r c) := by
  refine ⟨fun i => (s.data i).proj c ≫ₐ (s.data i).incl r, ?_⟩
  funext i j
  exact ((tRight (A.right j)).map_seq ..).symm

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem matched (k) : s.inc k ≫ₛ s.out k = A.id := by
  funext i j
  simp [inc,out,chain_apply,rack,Room.copies,Room.id,tMap_seq_tMap,BiproData.diag]

@[simp] theorem matched_chain (k) {B} (f : A.Arr B) :
    s.inc k ≫ₛ s.out k ≫ₛ f = f := by simp [← assoc]

variable [Finite J]

def pairing (i j) : BiproData (fun _ : J => A.pair i j) :=
  (tRight (A.right j)).mapBipro (s.data i)

theorem off {r c} (h : r ≠ c) : s.inc r ≫ₛ s.out c = 0 :=
  funext fun _ => funext fun _ => (s.pairing ..).off h

theorem rows {B} {f g : s.rack.Arr B} (h : ∀ k, s.inc k ≫ₛ f = s.inc k ≫ₛ g) : f = g :=
  funext fun i => funext fun j => (s.pairing i j).ext_out fun k =>
    congrFun (congrFun (h k) i) j

def matrix (m : J → J → A.End) : s.rack.End :=
  fun i j => (s.pairing i j).matrix (s.pairing i j) fun r c => m r c i j

@[simp] theorem cell_matrix (m : J → J → A.End) (r c) :
    s.cell (s.matrix m) r c = m r c :=
  funext fun i => funext fun j =>
    (s.pairing i j).entry_matrix (s.pairing i j) (fun a b => m a b i j) r c

theorem cells {f g : s.rack.End} (h : ∀ r c, s.cell f r c = s.cell g r c) : f = g :=
  funext fun i => funext fun j => (s.pairing i j).entry_ext (s.pairing i j) fun r c =>
    congrFun (congrFun (h r c) i) j

omit [Finite J] in
theorem total [Fintype J] : ∑ j, s.unit j j = s.rack.id := by
  funext i j
  simp only [Finset.sum_apply]
  exact (s.pairing i j).total

def extra (I : Type) (C : Ac.{0}) [Tensor C] (J : Type) [Finite J] : Room I C :=
  ⟨fun _ => (pins C J).obj, fun _ => tUnit C⟩

def ports : Plug A (extra I C J) s.rack :=
  ⟨fun i => jack (s.data i), fun _ => (tRUnit _).symm⟩

def repeatOn (f : A.End) : s.rack.End := s.ports.patch s.ports f

theorem feed (k : J) :
    ∃ g, s.inc k = (Plug.dry A).send s.ports A.id g := by
  refine ⟨knot _ _ (fun _ => (pins C J).incl k) (fun _ => aid _), ?_⟩
  erw [← knot_id A, Plug.send_knot]
  exact funext fun i => funext fun j => congrArg₂ (· ⊗ₐ ·)
    (jack_inc (s.data i) k).symm (fuse_id (tRUnit (A.right j)).symm).symm

@[simp] theorem inc_repeat (k) (f : A.End) :
    s.inc k ≫ₛ s.repeatOn f = f ≫ₛ s.inc k := by
  obtain ⟨g,h⟩ := s.feed k
  rw [h,repeatOn]
  nth_rw 2 [← Plug.dry_patch f]
  simp [Plug.patch,Plug.send_chain]

variable [Nonempty J] [Abel C] [Measured C] [TensorMeasured C]

theorem extra_pos : (extra I C J).Pos := ⟨fun _ => pins_pos, fun _ => by simp [extra]⟩

end Strip

namespace Play

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable [Abel C] [Measured C] [TensorMeasured C]
    {m : Motion I C} {L δ : ℝ}
    {A : Room I C} (z : Play m L δ A)
include z

variable {J : Type} [Finite J] [Nonempty J] (s : Strip A J)

theorem rack : Play m L δ s.rack := z.patch s.ports Strip.extra_pos

theorem repeat_shear (f : A.End) : m.shear _ (s.repeatOn f) = m.shear _ f :=
  z.patch_shear s.ports Strip.extra_pos f

theorem repeat_cost {f : A.End} (hf : A.Auto f) :
    m.cost _ (s.repeatOn f) = m.cost _ f :=
  z.good.boost A s.ports.boost _ z.pos Strip.extra_pos hf

end Play

end OAI.NumberTheory.Langlands.Recording.Console
