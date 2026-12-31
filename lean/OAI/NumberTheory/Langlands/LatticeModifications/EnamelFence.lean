module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.DiamondLipschitz

/-!
# Enamel meets a fence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C]

lemma killed_cut_tau_iff {X : C} {x : Sb X} {h} :
    Killed h x.obj ↔ (tau h X).push x = ⊥ := by
  rw [killed_cut_iff, ← le_bot_iff, Mor.push_le_iff]
  rw [← tau_ker]
  rfl

lemma killed_cut_clip {X : C} (x : Sb X) (h) :
    Killed h ((((tau h X).push x).proj).push x).obj := by
  rw [killed_cut_tau_iff, ← Mor.seq_push, ← tau_nat, Mor.seq_push, ← le_bot_iff,
    Mor.push_le_iff]
  exact (Sb.ker_proj _).ge

variable [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

lemma diamond_fence {X Y : C} {x : Sb X} {y : Sb Y} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : Killed (a+b) x.obj) (hy : Killed (a+b) y.obj) :
    diamond (a+b) x y ≤ ((tau a _).push x).fence ((tau b _).push y) := by
  change _ ≤ Mor.pull _ ⊥
  rw [← Mor.push_le_iff, diamond_push _ _ hx hy, diamond_subdivide ha hb
    (killed_cut_clip ..) (killed_cut_push hy _),
    killed_cut_tau_iff.mp (killed_cut_clip y b), diamond_bot_right]

variable {A B D : FB C}

lemma send_enamel {W} (hw : 0 ≤ W) (e : IsoA (A ⊗ₒ B) D)
    (x : Sb (win W A)) (y : Sb (win W B)) (h) :
    (prefArrow W e.inv).push (enamel e h x y) = diamond h x y := by
  rw [prefArrow, enamel, Mor.seq_push, ← Mor.seq_push ((win W).map e.hom),
    ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push, push_facet hw]

lemma enamel_rel {W} (hw : 0 ≤ W) (e : IsoA (A ⊗ₒ B) D)
    {x : Sb (win W A)} {y : Sb (win W B)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : Killed (a+b) x.obj) (hy : Killed (a+b) y.obj) :
    (prefArrow W e.inv).staram.rel ((tau a _).push x) ((tau b _).push y) (enamel e (a+b) x y) := by
  rw [Mor.staram_rel, ← Mor.push_le_iff, send_enamel hw]
  exact diamond_fence ha hb hx hy

end OAI.NumberTheory.Langlands.LatticeModifications
