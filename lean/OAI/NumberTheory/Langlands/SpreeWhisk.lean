module

public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows
public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Moving and whiskering specialized arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

open Wires

namespace Wires.MatMap.Extension

universe u v

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
variable {W : Wires N C} {V : Wires M D}
variable {F : AF N M} {f : W.MatMap V F} (K : f.Extension) {d : ℝ}

private lemma arr_diff {X Y} (a a' : Mor (W.eval d X) (W.eval d Y)) :
    K.arr (a - a') = K.arr a - K.arr a' := by
  rw [eq_sub_iff_add_eq, ← arr_add, sub_add_cancel]

lemma sub_graph_seq {P : Ac} (G : AF P N) {X Y}
    (a : Mor (W.eval d (G X)) (W.eval d (G Y))) :
    K.sub ((G.seq (W.eval d)).graphSb a) =
      (G.seq (F.seq (V.eval d))).graphSb (K.arr a) := by
  rw [AF.graphSb_as_ker, AF.graphSb_as_ker, sub_ker, arr_diff, arr_seq]
  simp only [AF.seq_map, arr_eval]

end Wires.MatMap.Extension

namespace Cloud.Spree

open Wires

variable {A B : Cloud} {F : AF A.N B.N} (s : A.Spree B F)
variable {c d : ℝ} {X Y Z : A.N}
variable {f f' : Mor (A.W.eval d X) (A.W.eval d Y)}
variable {g g' : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))}

variable {s}

lemma rel_seq_iff {P : Ac.{0}} (G : AF P A.N) {U V : P}
    {a : Mor (A.W.eval d (G U)) (A.W.eval d (G V))}
    {b : Mor (B.W.eval d (F (G U))) (B.W.eval d (F (G V)))} :
    s.Rel d a b ↔ s.sp ((G.seq (A.W.eval d)).graphSb a) =
      (G.seq (F.seq (B.W.eval d))).graphSb b := by
  refine ⟨fun h => ?_, (s.obs d).rel_of_seq_graph G⟩
  apply (len_faithful B.C).sb_eq
  · rw [AF.graphSb_as_ker, AF.graphSb_as_ker]
    exact (((s.rel_map _ (G.map bip.fst)).seq h).sub
      (s.rel_map _ (G.map bip.snd))).le_ker
  · rw [len_sp]
    simpa using (s.len_eval_scaled d (G U)).symm

variable [ExtensionKit.{0,0}] {m : A.S.Move} {n : B.S.Move}

lemma Rel.move (h : s.Rel d f g) (hm : s.Move m n) :
    s.Rel d ((A.R.storedAt d).move m f) ((B.R.storedAt d).move n g) := by
  have ha : A.R.moveSb m ((A.W.eval d).graphSb f) =
      (A.W.eval d).graphSb ((A.R.storedAt d).move m f) := by
    rw [← A.R.moveEx_arr]
    exact (A.R.moveEx m).sub_graph_seq (.id _) f
  unfold Rel at *
  rw [← ha, hm, h, ← B.R.moveEx_arr]
  exact (B.R.moveEx n).sub_graph_seq F g

lemma Print.move (h : s.Print d f) (hm : s.Move m n) :
    s.Print d ((A.R.storedAt d).move m f) := by
  obtain ⟨_, h⟩ := h
  exact (h.move hm).print

lemma Covers.move (h : s.Covers d f) (hm : s.Move m n) :
    s.Covers d ((A.R.storedAt d).move m f) := by
  obtain ⟨_, h, he⟩ := h
  refine ⟨_, h.move hm, ?_⟩
  rw [← A.R.moveSb_range, ← B.R.moveSb_range, hm, he]

section

variable {T : B.N} {e : AI (F.seq (tRight T)) ((tRight Z).seq F)}

private lemma whisk_graph (g : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))) (T : B.N) :
    B.R.cyl T ((F.seq (B.W.eval d)).graphSb g) =
      ((F.seq (tRight T)).seq (B.W.eval d)).graphSb ((B.R.activeAt d).wr g T) := by
  rw [← B.R.whiskEx_arr]
  exact (B.R.whiskEx T).sub_graph_seq F g

lemma Rel.wr_of_sq (h : s.Rel d f g) (hw : s.Whisk Z T e.app)
    {k : Mor (B.W.eval d (F (X ⊗ₒ Z))) (B.W.eval d (F (Y ⊗ₒ Z)))}
    (hk : (B.W.eval d).map (e.app X).hom ≫ₐ k =
      (B.R.activeAt d).wr g T ≫ₐ (B.W.eval d).map (e.app Y).hom) :
    s.Rel d ((A.R.activeAt d).wr f Z) k := by
  apply (rel_seq_iff (U := X) (V := Y) (tRight Z)).mpr
  have ha : A.R.cyl Z ((A.W.eval d).graphSb f) =
      ((tRight Z).seq (A.W.eval d)).graphSb ((A.R.activeAt d).wr f Z) :=
    whisk_graph (A := A) (F := .id _) f Z
  unfold Rel at h
  rw [← ha, hw, h, whisk_graph]
  let j := e.post (B.W.eval d)
  exact j.hom.graphSb_eq _ _ (j.app X).hom_epic hk

lemma Rel.wr (h : s.Rel d f g) (hw : s.Whisk Z T e.app) :
    s.Rel d ((A.R.activeAt d).wr f Z)
      ((B.W.eval d).map (e.app X).inv ≫ₐ (B.R.activeAt d).wr g T ≫ₐ
        (B.W.eval d).map (e.app Y).hom) := by
  apply h.wr_of_sq hw
  rw [← Mor.seq_assoc, ← AF.map_seq]
  simp

lemma Print.wr (h : s.Print d f) (hw : s.Whisk Z T e.app) :
    s.Print d ((A.R.activeAt d).wr f Z) := by
  obtain ⟨_, h⟩ := h
  exact (h.wr hw).print

lemma Covers.wr (h : s.Covers d f) (hw : s.Whisk Z T e.app) :
    s.Covers d ((A.R.activeAt d).wr f Z) := by
  obtain ⟨_, h, he⟩ := h
  refine ⟨_, h.wr hw, ?_⟩
  have epi : ((B.W.eval d).map (e.app X).inv).Epic :=
    ((B.W.eval d).iso (e.app X)).inv_epic
  rw [Mor.range_seq, epi.range, Mor.push_top, Mor.range_seq, ← A.R.cyl_range, hw, ← he,
    B.R.cyl_range]

end

end Cloud.Spree
end OAI.NumberTheory.Langlands
