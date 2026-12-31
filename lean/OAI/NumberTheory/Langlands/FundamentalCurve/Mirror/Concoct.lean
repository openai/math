module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mul
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! Testing mosaic multiplication on emissions. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open CategoryTheory.Langlands

open ED Code Torsion
open scoped Ac Space

set_option autoImplicit false
variable {L : Type} [AddCommGroup L]
variable [Phases]

variable [Division] [TorsionData] [UnaryLaws]
variable {C : Ac.{0}} [Abel C] [Space C] [Tensor C]

private lemma emit_pair {X Y Z W : C} (a : Tile L X) (b : Tile L Y) (x d u e v)
    (i : Mor X Z) (j : Mor Y W)
    {U : Tape P (Z ⊗ₒ W)}
    (h : ∀ (f : (a.badge.track x d u).Seed) (g : (b.badge.track x e v).Seed),
      U.has (fun s => (a.act f s ≫ₐ i) ⊗ₐ (b.act g s ≫ₐ j))) :
    U.has (fun s => ((a.roll x d u).val s ≫ₐ i) ⊗ₐ ((b.roll x e v).val s ≫ₐ j)) := by
  obtain ⟨_, _, _, _, hs⟩ := (a.weave (x:=x) (d:=d) (u:=u)).all
  obtain ⟨_, _, _, _, ht⟩ := (b.weave (x:=x) (d:=e) (u:=v)).all
  simp only [hs,ht,Mor.sum_seq,Mor.seq_assoc,sum_tMap,tMap_sum]
  refine Tape.has_sum (fun _ _ => Tape.has_sum (fun _ _ => ?_))
  conv => arg 2; ext; rw [← tMap_seq_tMap]
  exact (h _ _).comp _

namespace Mosaic
variable {X Y : C}

variable {a : Mosaic L X} {b : Mosaic L Y} {c : Mosaic L (X ⊗ₒ Y)}

omit [Tensor C] in
lemma slot (a : Mosaic L X) (i) {x d u} (f : ((a.tile i).badge.track x d u).Seed) :
    (a.curve x d u).has (fun s => (a.tile i).act f s ≫ₐ a.split.incl i) :=
  Tape.has.incl_collect ((a.tile i).weave.ok f)

lemma concoct {x d u e v}
    (h : ∀ i j (f : ((a.tile i).badge.track x d u).Seed) (g : ((b.tile j).badge.track x e v).Seed),
      (c.curve x (d+e) (u+v)).has (fun s =>
        ((a.tile i).act f s ≫ₐ a.split.incl i) ⊗ₐ
        ((b.tile j).act g s ≫ₐ b.split.incl j))) :
    (a.curve x d u).multiplies (b.curve x e v) (c.curve x (d+e) (u+v)) := by
  unfold Tape.multiplies
  rw [curve,curve]
  simp only [Tape.collect,Fold.join,sum_tMap,tMap_sum,Mor.seq_assoc]
  refine Tape.has_sum (fun i _ => Tape.has_sum (fun j _ => ?_))
  conv => arg 2; ext; rw [← tMap_seq_tMap]
  exact (emit_pair _ _ _ _ _ _ _ _ _ (h j i)).comp _

end Mosaic

omit [Abel C] [Tensor C] in
lemma Tile.map_act {N : Ac.{0}} [Space N] {X : N} (t : Tile L X)
    {F : AF N C} (hf : Linear F) {x d u} (f : (t.badge.track x d u).Seed) (s) :
    (t.map F hf).act (x:=x) (d:=d) (u:=u) f s = F.map (t.act f s) := by
  erw [Tile.act_def,Tile.act_def]
  exact t.grid.map_move ..


namespace Tile.Pair

variable [PhaseLaws] {N : Ac.{0}} [Space N] [Tensor N] {X Y : N}
variable {Z W : C}
variable {F G H : AF N C} {hf : Linear F} {hg : Linear G}
variable {a : Tile L X} {b : Tile L Y} {c : Tile L (X ⊗ₒ Y)}

lemma couple (h : a.Pair b c) (hh : Linear H)
    {x d u e v} (f : ((a.map F hf).badge.track x d u).Seed)
    (g : ((b.map G hg).badge.track x e v).Seed)
    {U : Tape P (Z ⊗ₒ W)}
    {i : Mor (F X) Z} {j : Mor (G Y) W}
    {k : Mor (H (X ⊗ₒ Y)) (Z ⊗ₒ W)}
    {r : Mor (F X ⊗ₒ G Y) (H (X ⊗ₒ Y))}
    (hr : i ⊗ₐ j = r ≫ₐ k)
    (nat : ∀ i j, F.map i ⊗ₐ G.map j ≫ₐ r = r ≫ₐ H.map (i ⊗ₐ j))
    (hu : ∀ m : ((c.map H hh).badge.track x (d+e) (u+v)).Seed,
      U.has (fun s => (c.map H hh).act m s ≫ₐ k)) :
    U.has (fun s =>
      ((a.map F hf).act f s ≫ₐ i) ⊗ₐ
      ((b.map G hg).act g s ≫ₐ j)) := by
  obtain ⟨m,hm⟩ := h.act (x:=x) (d:=d) (e:=e) (u:=u) (v:=v) f g
  convert (hu m).comp r using 1
  funext s
  erw [map_act,map_act,map_act,hm,← tMap_seq_tMap,hr,

    ← Mor.seq_assoc,nat,Mor.seq_assoc]

end Tile.Pair

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
