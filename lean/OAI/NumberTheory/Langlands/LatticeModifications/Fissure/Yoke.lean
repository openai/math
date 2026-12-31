module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Ferry
public import OAI.NumberTheory.Langlands.OrientKnot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
import OAI.NumberTheory.Langlands.SbFactor

/-! # Ferry decomposition -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open CategoryTheory.Langlands
open PIT
open scoped Ac

variable {I : Type} {M : Machine I} {i : I}

private theorem sum_push_le {C : Ac} [Abel C] {X Y : C}
    {u : Sb X} {v : Sb Y} {J : Type} (s : Finset J) (f : J → Mor X Y)
    (h : ∀ j, (f j).push u ≤ v) :
    (∑ j ∈ s, f j).push u ≤ v := by
  classical
  apply Mor.sends_iff_push.mp
  intro x hx
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Mor.zero_apply]; exact v.zero_mem
  | insert j s k ih =>
    rw [Finset.sum_insert k,Mor.add_apply]
    exact v.add_mem (Mor.sends_iff_push.mpr (h j) hx) ih

theorem wr_bipro {N : Bench} {p : Lamp N} (br : p.Bright)
    {X} (u : p.Cut X) {J : Type} [Fintype J] (y : J → N.N) :
    p.wr u (bipro y) = Finset.univ.sup fun j =>
      (p.eval.map (X ◁ₐ bipro.incl y j)).push (p.wr u (y j)) := by
  apply le_antisymm _ (Finset.sup_le fun _ _ => br.wr_natural ..)
  rw [← Mor.aid_push (p.wr u (bipro y)), ←p.eval.map_aid,
    ←tMap_aid, ←bipro.total, tMap_sum, AF.map_sum]
  refine sum_push_le _ _ fun j => ?_
  rw [wl_seq, AF.map_seq, Mor.seq_push]
  exact (Mor.push_mono _ (br.wr_natural ..)).trans (Finset.le_sup
    (f := fun j => (p.eval.map (X ◁ₐ bipro.incl y j)).push (p.wr u (y j))) (Finset.mem_univ j))

def buckle (x y : Atom (M.N i) Grade) : Bool → Atom (M.N i) Grade
  | false => x.mul y
  | true => y.mul x

def belt (x y : Atom (M.N i) Grade) : (rev : Bool) →
    Mor (M.base i x ⊗ₒ M.base i y) (M.base i (buckle x y rev))
  | false => (M.R i).knot x y
  | true => (tBraid ..).hom ≫ₐ (M.R i).knot y x

def aisle (a b : Pkt (M.N i) Grade) : (rev : Bool) →
    a.idx × b.idx ≃ (ferry a b rev).idx
  | false => .refl _
  | true => .prodComm ..

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
