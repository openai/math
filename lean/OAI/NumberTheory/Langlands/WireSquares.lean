module

public import OAI.NumberTheory.Langlands.BatteryArrow
public import OAI.NumberTheory.Langlands.Commute
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Cylinder

/-!
# Arrow compatibility of batteries, commuting pairs, and cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open HeckeLFunctions

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {H K X Y Z : C}

namespace HeckeLFunctions.Scope

variable (S)

theorem graph_cyl (f : S.A X Y) (Z) :
    S.sys.ten.cyl Z (S.graph f) = S.gph (tRight Z) (f ▷ₐ S.i Z) := by
  erw [S.gph_shift]
  change _ = S.sys.pre _ (S.graph (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) _)
  erw [S.graph_whisker, ← S.sys.map_inv, PP.map_inv_hom]

variable {S}

-- More generally by link characterization
lemma gph_link (D : AF C C) (f : S.A (D X) (D Y)) (g : S.A (D X) (D (bip X Y)))
    (h : g ≫ₐ S.i.map (D.map bip.fst) = aid _) (k : g ≫ₐ S.i.map (D.map bip.snd) = f) :
    S.gph D f = S.push g ⊤ := by
  rw [gph_shift, S.graph_of_link (f := f) (g ≫ₐ S.i.map (D.bipIso X Y).hom)]
  · rw [S.push_seq, S.push_map, ← S.sys.map_inv, PP.map_inv_hom]
  · rw [Mor.seq_assoc, ← S.i.map_seq, AF.bipIso_hom_fst, h]
  · rw [Mor.seq_assoc, ← S.i.map_seq, AF.bipIso_hom_snd, k]

lemma gph_seq (D A : AF C C) {f : S.A (A (D X)) (A (D Y))} :
    S.gph (D.seq A) f = S.sys.pre (A.map (D.bipIso X Y).hom) (S.gph A f) :=
  AF.seq_graphSb (A.seq S.F.toAF) D (S.val f)

theorem gph_cyl (D : AF C C) (f : S.A (D X) (D Y)) (Z) :
    S.sys.ten.cyl Z (S.gph D f) =
      S.gph (D.seq (tRight Z)) (f ▷ₐ S.i Z) := by
  rw [gph_shift, S.sys.ten.cyl_pre, S.graph_cyl]
  exact (gph_seq D (tRight Z)).symm

theorem lcyl_push (f : S.A X Y) (p) (H) :
    S.sys.ten.lcyl H (S.push f p) = S.push (X := H ⊗ₒ X) (Y := H ⊗ₒ Y)
      (S.i H ◁ₐ f) (S.sys.ten.lcyl H p) := by
  unfold TensorPP.lcyl
  erw [S.cyl_push, ← S.push_map, ← S.push_map, ← S.push_seq, ← S.push_seq]
  refine congrArg (fun a => S.push a _) ?_
  have bx := congrArg IsoA.hom (S.i_braid X H)
  have by' := congrArg IsoA.hom (S.i_braid Y H)
  exact Eq.trans (congrArg (_ ≫ₐ ·) by') ((tBraid_nat f (aid _)).trans
    (congrArg (· ≫ₐ _) bx.symm))

theorem graph_lcyl (f : S.A X Y) (H) :
    S.sys.ten.lcyl H (S.graph f) = S.gph (X := X) (Y := Y) (tLeft H) (S.i H ◁ₐ f) := by
  obtain ⟨g,h,k⟩ := S.link f
  rw [S.graph_of_link g h k, lcyl_push, TensorPP.lcyl, S.sys.ten.cyl_top, PP.map_hom_top]
  symm
  apply gph_link
  · change _ ≫ₐ S.i.map (H ◁ₐ bip.fst) = _
    rw [S.i_tensor, S.i.map_aid]
    erw [← wl_seq, h, tMap_aid]; rfl
  · change _ ≫ₐ S.i.map (H ◁ₐ bip.snd) = _
    rw [S.i_tensor, S.i.map_aid]
    erw [← wl_seq, k]; rfl

end HeckeLFunctions.Scope

namespace WireSys.Loader

variable (L : S.sys.Loader T.sys H)

theorem arr_whisker (f : S.A X Y) (Z) :
    (L.arr f) ▷ₐ T.i Z ≫ₐ T.i.map (tAssoc H Y Z).hom =
      T.i.map (tAssoc H X Z).hom ≫ₐ L.arr (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ S.i Z) := by
  let a : AT ((tLeft H).seq (tRight Z)) ((tRight Z).seq (tLeft H)) :=
    ⟨fun X => (tAssoc H X Z).hom, fun x => tAssoc_nat (aid H) x (aid Z)⟩
  apply Scope.square_of_gph (X := X) (Y := Y) a
  rw [← Scope.gph_cyl]
  change _ ≤ T.gph (X := X) (Y := Y) ((tRight Z).seq (tLeft H)) (L.arr (X := tRight Z X) (Y := tRight Z Y) _)
  rw [← L.gph, ← L.graph, ← S.graph_cyl, L.cyl]; exact le_rfl

lemma _root_.OAI.NumberTheory.Langlands.slide_nat (H K : C) (f : Mor X Y) :
    H ◁ₐ (K ◁ₐ f) ≫ₐ (tSlide H K Y).hom =
      (tSlide H K X).hom ≫ₐ K ◁ₐ (H ◁ₐ f) := by
  apply (tAssoc H K X).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← tAssoc_nat, tMap_aid, Mor.seq_assoc, slide_hom,
    IsoA.hom_inv_seq, slide_hom, Mor.seq_assoc, IsoA.hom_inv_seq]
  exact fork_nat (tBraid H K) f

theorem Braid.arrow {L : S.sys.Loader S.sys H} {M : S.sys.Loader S.sys K}
    (f : S.A X Y) (h : L.Braid M (S.graph f)) :
    L.arr (M.arr f) ≫ₐ S.i.map (tSlide H K Y).hom =
      S.i.map (tSlide H K X).hom ≫ₐ M.arr (L.arr f) := by
  let a : AT ((tLeft K).seq (tLeft H)) ((tLeft H).seq (tLeft K)) :=
    ⟨fun X => (tSlide H K X).hom, slide_nat H K⟩
  refine Scope.square_of_gph (X := X) (Y := Y) a ?_
  unfold Braid at h
  rw [M.graph, L.gph, L.graph, M.gph] at h
  exact h.le

end WireSys.Loader

end OAI.NumberTheory.Langlands
