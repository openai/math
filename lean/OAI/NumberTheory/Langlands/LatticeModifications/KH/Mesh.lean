module

public import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.CategoryTheory.Langlands.LocalProfileTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Bills
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Rectangles
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Meshing jets: defect bound

Generic cuts in two libraries. Offer rectangles before reduction.
Suppose they fit in cuts with respective fees; test by gap in
reduction to that fee. Then the rectangle product fits in the mesh
at the **sum fee**, with defects added weighted by the other offer rank.
This uses the ideal-like mesh (rather than product of both targets);
on the bill side it's the mixed-price inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
    {A B W : FB C}
    {h u v : ℝ}

def mesh (j : Mor (A ⊗ₒ B) W) (X : Sb (gen C A)) (Y : Sb (gen C B)) :=
  ((gen C).map j).push (X.tensor (⊤ : Sb (gen C B)) ⊔ (⊤ : Sb (gen C A)).tensor Y)

set_option backward.isDefEq.respectTransparency.types false in
theorem mesh_mono (j : Mor (A ⊗ₒ B) W) {X X' Y Y'} (x : X ≤ X') (y : Y ≤ Y') :
    mesh j X Y ≤ mesh j X' Y' :=
  Mor.push_mono _ (sup_le_sup (Sb.tensor_mono x le_rfl) (Sb.tensor_mono le_rfl y))


variable [Subsingleton (Eval C)]

private lemma gap_side (S : Sb (gen C A)) (T : Sb (gen C B))
    (E : Sb (win h A)) (F : Sb (win h B)) (f : F ≤ genRed h T) :
    gap ((genRed h S).tensor F) (E.tensor F) ≤ gap (genRed h S) E * rk T := by
  rw [Sb.tensor_eq_push_right,Sb.tensor_eq_push_right]
  apply (Mor.gap_push ..).trans
  apply Epic.gap_sub _ _ (killed_win ..) (tRight_rightExact _)
  exact fun _ hx => (Epic.cost_tensor hx ((killed_win ..).sub F)).trans
    (mul_le_mul_of_nonneg_left (Epic.reserve_profile f _) ((len _).nonneg _))

omit [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
private lemma gap_lower (S X : Sb (gen C A)) (le : u ≤ h) :
    gap (genRed h S) (genRed h X ⊔ D u _) = gap (genRed u S) (genRed u X) := by
  rw [← genRed_down S le,← genRed_down X le, Mor.gap_gc, Mor.pull_push,
    ← (exact_tau_down A le).range, TauDepth.tau_range]


private lemma gap_facet (S : Sb (gen C A)) (T : Sb (gen C B))
    (E : Sb (win h A)) (F : Sb (win h B)) :
    gap ((genRed h S).tensor (genRed h T)) (E.tensor F) ≤
      gap (genRed h S) E * rk T + gap (genRed h T) F * rk S := by
  let x := genRed h S ⊓ E
  have gx : gap (genRed h S) x = gap (genRed h S) E := by
    rw [gap,gap,← inf_assoc,inf_idem]
  apply (gap_triangle _ (x.tensor (genRed h T)) _).trans
  rw [← gx]
  refine add_le_add (gap_side _ _ _ _ le_rfl) ((gap_anti_right
    (Sb.tensor_mono (show x ≤ E from inf_le_right) le_rfl) _).trans ?_)
  rw [← Sb.braid_push_tensor _ x, ← Sb.braid_push_tensor F x]
  exact (Mor.gap_push ..).trans (gap_side _ _ _ _ inf_le_left)

private lemma fused_le (X : Sb (gen C A)) (Y : Sb (gen C B))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u + v = h) :
    (genRed h X ⊔ D u _).tensor (genRed h Y ⊔ D v _) ≤
      genRed (B := A ⊗ₒ B) h (X.tensor (⊤ : Sb (gen C B)) ⊔ (⊤ : Sb (gen C A)).tensor Y) := by
  rw [Sb.sup_tensor, Sb.tensor_sup (D u _), Epic.D_tensor_D _ _ hu hv, e]

  refine sup_le (le_trans ?_ (genRed_mono (B := A ⊗ₒ B) h le_sup_left))
    (sup_le (le_trans ?_ (genRed_mono (B := A ⊗ₒ B) h le_sup_right)) ?_)
  · rw [genRed_tensor,genRed_top]
    exact Sb.tensor_mono le_rfl le_top
  · rw [genRed_tensor,genRed_top]
    exact Sb.tensor_mono le_top le_rfl
  · exact le_trans (killed_win _ (A ⊗ₒ B)).D_eq.le bot_le

lemma invoice_mesh {j : Mor (A ⊗ₒ B) W} (iso : j.IsIso)
    (S X : Sb (gen C A)) (T Y : Sb (gen C B))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u + v = h) :
    gap (genRed h (((gen C).map j).push (S.tensor T)))
        (genRed h (mesh j X Y)) ≤
      gap (genRed u S) (genRed u X) * rk T + gap (genRed v T) (genRed v Y) * rk S := by
  rw [mesh,genRed_push iso.strictMono,genRed_push iso.strictMono]
  apply (Mor.gap_push ..).trans
  rw [genRed_tensor, ← gap_lower _ _ (show u ≤ h by linarith),
      ← gap_lower _ _ (show v ≤ h by linarith)]
  exact (gap_anti_right (fused_le _ _ hu hv e) _).trans (gap_facet ..)

end OAI.NumberTheory.Langlands.LatticeModifications.KH
