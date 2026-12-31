module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Amp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ReduceMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Windows under amplified ultralimit passage

On place windows the amplified passage transports arrows and subobjects.
Compatibility with tensoring by a constant bundle (along a diagonal)
includes arrows and cuts on its windows. We deduce this from compatibility
on integral arrows, using that every window cut (including the graph
of any arrow) is a range from reducing a bundle map.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

variable {I : Type} {U : UFrame I} {R : Arith} {p : Passage U (fun _ => R) R}
  {H A B C : I → R.Bundle} {X Y Z : R.Bundle}

namespace Rep

variable {v : R.Place} {s t : ℝ} (a : Rep p H A X) (b : Rep p H B Y)
  (c : Rep p H C Z) (br : PlaceBridge p (fun _ => v) v)

local notation "F" => v.reduce s t

def win (D : ∀ i, Sb (F (A i).obj)) : Sb (F X.obj) :=
  br.win a.bridge s t (fun i => v.rgt s t (H i) (A i) (D i))

variable [GoodModelAPI]

def winMor (f : ∀ i, Mor (F (A i).obj) (F (B i).obj)) : Mor (F X.obj) (F Y.obj) :=
  br.mor a.bridge b.bridge (fun i => v.rgtMap (H i) (A i) (B i) (f i))

lemma winMor_congr {f g : ∀ i, Mor (F (A i).obj) (F (B i).obj)}
    (h : ∀ᶠ i in U.f, f i = g i) :
    a.winMor b br f = a.winMor b br g :=
  br.mor_congr _ _ (h.mono fun _ hi => by rw [hi])

lemma winMor_seq (f : ∀ i, Mor (F (A i).obj) (F (B i).obj))
    (g : ∀ i, Mor (F (B i).obj) (F (C i).obj)) :
    a.winMor c br (fun i => f i ≫ₐ g i) = a.winMor b br f ≫ₐ b.winMor c br g := by
  unfold winMor
  rw [← br.mor_seq]
  exact br.mor_congr _ _ (Eventually.of_forall fun _ => v.rgtMap_seq ..)

lemma winMor_reduce (f : ∀ i, Mor (A i).obj (B i).obj) :
    a.winMor b br (fun i => (F).map (f i)) = (F).map (a.mor b f) := by
  simp only [winMor, v.rgtMap_reduce]
  exact br.mor_reduce ..

lemma win_pull (f : ∀ i, Mor (F (A i).obj) (F (B i).obj))
    (D : ∀ i, Sb (F (B i).obj)) :
    a.win br (fun i => (f i).pull (D i)) = (a.winMor b br f).pull (b.win br D) := by
  unfold win winMor
  rw [← br.win_pull]
  simp only [v.rgtMap_pull]

lemma win_sup (D E : ∀ i, Sb (F (A i).obj)) :
    a.win br (fun i => D i ⊔ E i) = a.win br D ⊔ a.win br E := by
  simp only [win, v.rgt_sup]
  rw [← br.win_sup]

lemma win_range (f : ∀ i, Mor (F (A i).obj) (F (B i).obj)) :
    b.win br (fun i => (f i).range) = (a.winMor b br f).range := by
  unfold win winMor
  rw [← br.win_range]
  simp only [v.rgtMap_range]

lemma tendsto_len (D : ∀ i, Sb (F (A i).obj)) :
    Tendsto (fun i => (H i).rank * v.len (D i).obj) U.f (𝓝 (v.len (a.win br D).obj)) :=
  (br.tendsto_len_win ..).congr fun _ => v.len_rgt ..

variable {m : Map R R} (d : Diagonal p m) (hv : m.place v = v)

omit [GoodModelAPI] in
lemma span (g : Mor (F Y.obj) (F Z.obj)) :
    ∃ (W : R.Bundle) (f : Mor W.obj Y.obj) (k : Mor W.obj Z.obj),
      ((F).map f).Epic ∧ (F).map f ≫ₐ g = (F).map k := by
  let l : Mor (F Y.obj) (F (Y.bip Z).obj) :=
    bip.lift (aid _) g ≫ₐ ((F).bipIso Y.obj Z.obj).inv
  obtain ⟨W,k,hk⟩ := v.exists_range_reduce (Y.bip Z) s t l.range
  have h₁ : l ≫ₐ (F).map bip.fst = aid _ := by simp [l]
  have h₂ : l ≫ₐ (F).map bip.snd = g := by simp [l]
  refine ⟨W, k ≫ₐ bip.fst, k ≫ₐ bip.snd, ?_, ?_⟩
  · rw [AF.map_seq, Mor.epic_iff_range, Mor.range_seq, hk, ← Mor.range_seq, h₁]
    simp
  · rw [AF.map_seq, AF.map_seq, Mor.seq_assoc, ← sub_eq_zero, ← Mor.seq_sub,
      ← Mor.range_le_ker_iff, hk, Mor.range_le_ker_iff, Mor.seq_sub, h₂,
      ← Mor.seq_assoc, h₁, Mor.aid_seq, sub_self]

private abbrev right (g : Mor (F Y.obj) (F Z.obj)) :=
  (a.tensor (d.bridge Y)).winMor (a.tensor (d.bridge Z)) br
    (fun i => v.rgtMap (A i) Y Z g)

private lemma right_reduce (g : Mor Y.obj Z.obj) :
    a.right br d ((F).map g) =
      v.rgtMap X (m.bundle Y) (m.bundle Z) ((F).map (m.c.map g)) := by
  simp only [right, v.rgtMap_reduce]
  rw [winMor_reduce, mor_tensor, mor_aid, d.mor]

include hv in
lemma win_rgt (D : Sb (F Y.obj)) :
    (a.tensor (d.bridge Y)).win br (fun i => v.rgt s t (A i) Y D) =
      v.rgt s t X (m.bundle Y)
        ((m.reduceHom v v s t Y.obj).push (m.c.sub D)) := by
  obtain ⟨W,f,rfl⟩ := v.exists_range_reduce Y s t D
  simp only [← v.rgtMap_range]
  rw [win_range (a.tensor (d.bridge W))]
  change (a.right br d _).range = _
  rw [right_reduce, v.rgtMap_range, m.exactC.sub_range, ← Mor.range_seq,
    m.reduceHom_nat hv]
  rw [← m.reduceIso_hom hv, (m.reduceIso hv s t W.obj).hom_epic.range_seq]

private lemma right_epi (g : Mor (F Y.obj) (F Z.obj)) (hg : g.Epic) :
    (a.right br d g).Epic := by
  rw [right, Mor.epic_iff_range, ← win_range]
  simp only [win, v.rgtMap_range, Mor.epic_iff_range.mp hg, v.rgt_top]
  exact br.win_top ..

include hv in
lemma winMor_rgt (g : Mor (F Y.obj) (F Z.obj)) :
    (a.tensor (d.bridge Y)).winMor (a.tensor (d.bridge Z)) br
      (fun i => v.rgtMap (A i) Y Z g) =
      v.rgtMap X (m.bundle Y) (m.bundle Z) (m.reduceInv v v s t Y.obj ≫ₐ m.c.map g ≫ₐ
        m.reduceHom v v s t Z.obj) := by
  obtain ⟨W,f,k,hf,hk⟩ := span g
  apply (a.right_epi br d _ hf).cancel.mp
  rw [right, ← winMor_seq]
  simp only [← v.rgtMap_seq, hk]
  change a.right br d _ = a.right br d _ ≫ₐ _
  rw [right_reduce, right_reduce, ← v.rgtMap_seq]
  apply congrArg (v.rgtMap X _ _)
  apply (m.reduceIso hv s t W.obj).hom_epic.cancel.mp
  rw [← Mor.seq_assoc, m.reduceIso_hom, ← m.reduceHom_nat hv, ← m.reduceHom_nat hv,
    Mor.seq_assoc, ← m.reduceIso_hom hv s t Y.obj, ← m.reduceIso_inv hv, IsoA.hom_inv_seq,
    ← Mor.seq_assoc, ← AF.map_seq, hk]

end Rep

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
