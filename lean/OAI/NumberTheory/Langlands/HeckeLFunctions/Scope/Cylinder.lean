module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Graphs and cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac
open bip
variable {C : Ac.{0}} [Tensor C] (S : Scope C)
  {X Y Z : C}

theorem push_seq (f : S.A X Y) (g : S.A Y Z) (p) :
    S.push (f ≫ₐ g) p = S.push g (S.push f p) :=
  Mor.seq_push (S.val f) (S.val g) _

theorem push_map (f : Mor X Y) (p) :
    S.push (S.i.map f) p = S.sys.map f p := rfl

theorem sub_cyl (Y) (p : S.Cut X) :
    S.sub (S.sys.ten.cyl Y p) =
      (S.F.mul X Y).hom.push ((S.sub p).tensor ⊤) := by rw [Sb.tensor_top]; rfl

theorem cyl_push (f : S.A X Y) (p) (Z : C) :
    S.sys.ten.cyl Z (S.push f p) =
      S.push (f ▷ₐ S.i Z) (S.sys.ten.cyl Z p) := by
  change (S.F.mul Y Z).hom.push ((tRight _).sub _) = (S.val (f ▷ₐ S.i Z)).push (S.sub _)
  erw [← Sb.tensor_top, S.sub_cyl, ← Mor.seq_push, S.val_tensor, S.F.mul_tm,
    Mor.seq_push, Sb.push_tensor, show S.val (aid (S.i Z)) = aid _ from rfl]
  simp
  rfl

theorem link (f : S.A X Y) :
    ∃ g : S.A X (bip X Y), g ≫ₐ S.i.map fst = aid _ ∧ g ≫ₐ S.i.map snd = f := by
  refine ⟨lift (aid _) f ≫ₐ (S.i.bipIso _ _).inv, ?_, ?_⟩
  · rw [Mor.seq_assoc, ← S.i.bipIso_hom_fst, IsoA.inv_hom_seq, lift_fst]
  · rw [Mor.seq_assoc, ← S.i.bipIso_hom_snd, IsoA.inv_hom_seq, lift_snd]

theorem graph_of_link {f : S.A X Y} (g : S.A X (bip X Y))
    (h : g ≫ₐ S.i.map fst = aid _) (k : g ≫ₐ S.i.map snd = f) :
    S.graph f = S.push g ⊤ := by
  change S.val g ≫ₐ S.F.map fst = aid _ at h
  change S.val g ≫ₐ S.F.map snd = S.val f at k
  have e (x) : S.val g x = S.F.pair x (S.val f x) := by
    apply S.F.pair_ext
    · rw [← Mor.seq_apply,h]; simp
    · rw [← Mor.seq_apply,k]; simp
  change S.F.graphSb (S.val f) = (S.val g).push ⊤
  apply Sb.ext
  rw [S.F.forall_pair]
  simp only [AF.pair_mem_graphSb, Mor.mem_push, e, AF.pair_inj, Sb.mem_top]
  simp

theorem graph_whisker (f : S.A X Y) (Z : C) :
    S.graph (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ S.i Z) =
      S.sys.map ((tRight Z).bipIso X Y).hom (S.sys.ten.cyl Z (S.graph f)) := by
  obtain ⟨g,h,k⟩ := S.link f
  erw [S.graph_of_link g h k, S.cyl_push, S.sys.ten.cyl_top,
    ← S.push_map, ← S.push_seq]
  apply S.graph_of_link
  · rw [Mor.seq_assoc, ← S.i.map_seq, AF.bipIso_hom_fst]
    change _ ≫ₐ S.i.map (fst ▷ₐ Z) = _
    rw [S.i_tensor, S.i.map_aid, ← wr_seq, h, tMap_aid]
    rfl
  · rw [Mor.seq_assoc, ← S.i.map_seq, AF.bipIso_hom_snd]
    change _ ≫ₐ S.i.map (snd ▷ₐ Z) = _
    rw [S.i_tensor, S.i.map_aid, ← wr_seq, k]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
