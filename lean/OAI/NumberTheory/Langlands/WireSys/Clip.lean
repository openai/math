module

public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Clipping a spectated cut

Convenience versions of attainment for a cut near a cylinder
**after embedding**. Even if we don't know which extension or
which cylinder, we can recover a bare cut: in an attained source,
the descent choice competes with each such approximation.
No spectator mass condition with the distances on the spectator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {T : WireSys C} {X : C}

section
variable {Y : C}

open Classical in
def clip (p : S.pred (X ⊗ₒ Y)) : S.pred X :=
  have : Nonempty (S.pred X) := ⟨⊥⟩
  epsilon (fun x => dist (S.ten.cyl Y x) p * S.mass Y ≤ S.replicaDist p p)

lemma clip_le [S.Attained] (p : S.pred (X ⊗ₒ Y)) (e : S.Emb T) (y : T.pred X) :
    dist (S.ten.cyl Y (S.clip p)) p ≤ 2 * dist (T.ten.cyl Y y) (e p) := by
  rcases (S.mass_nonneg Y).eq_or_lt with h|h
  · refine le_trans ?_ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) dist_nonneg)
    rw [dist_eq_rdist, rdist_eq, sub_nonpos]
    apply (S.rk_le_mass _).trans
    rw [mass_tensor, ← h, mul_zero]
    exact S.rk_nonneg _
  let a : S.Sample X := ⟨Y,h,p⟩
  rw [← div_le_div_iff_of_pos_right h, two_mul, add_div]
  conv_rhs => rw [e.mass_eq]
  change a.err _ ≤ (a.map e).err y + (a.map e).err y
  apply le_trans _ ((a.map e).D_le_err_add (a.map e) y)
  rw [Sample.D_map, Sample.err_le_D_iff]
  exact Classical.epsilon_spec (S.descend h p)

end

variable {Y Z B : C.op}

def clipOp (p : S.op.pred (X.op ⊗ₒ Y)) : S.pred X :=
  S.clip ((S.toOp (X ⊗ₒ Y.unop)).symm p)

lemma clipOp_le [S.Attained] (p : S.op.pred (X.op ⊗ₒ Y)) (e : S.Emb T) (y : T.pred X) :
    dist (S.op.ten.cyl Y (S.toOp _ (S.clipOp p))) p ≤
      2 * dist (T.op.ten.cyl Y (T.toOp _ y)) (e.op p) := by
  have g := S.clip_le ((S.toOp (X ⊗ₒ Y.unop)).symm p) e y
  rw [← S.dist_toOp, ← T.dist_toOp] at g
  exact g

/-- On an opposed cut with two spectators. -/
def clipTwo (p : S.op.pred ((X.op ⊗ₒ Y) ⊗ₒ Z)) : S.pred X :=
  S.clipOp (S.op.map (tAssoc ..).hom p)

lemma clipTwo_le [S.Attained] (p : S.op.pred ((X.op ⊗ₒ Y) ⊗ₒ Z)) (e : S.Emb T) (y : T.pred X) :
    dist (S.op.ten.cyl Z (S.op.ten.cyl Y (S.toOp _ (S.clipTwo p)))) p ≤
      2 * dist (T.op.ten.cyl Z (T.op.ten.cyl Y (T.toOp _ y))) (e.op p) := by
  rw [← S.op.dist_map_hom (tAssoc ..), ← T.op.dist_map_hom (tAssoc ..),
    TensorPP.cyl_assoc, TensorPP.cyl_assoc, ← e.op.app_map]
  exact S.clipOp_le _ e y

/-- Also with an extra spectator on the left. -/
def clipMore (p : S.op.pred (B ⊗ₒ ((X.op ⊗ₒ Y) ⊗ₒ Z))) : S.pred X :=
  S.clipTwo (S.op.map (tAssoc ..).hom (S.op.map (tBraid ..).hom p))

lemma clipMore_le [S.Attained] (p : S.op.pred (B ⊗ₒ ((X.op ⊗ₒ Y) ⊗ₒ Z)))
    (e : S.Emb T) (y : T.pred X) :
    dist (S.op.ten.lcyl B (S.op.ten.cyl Z (S.op.ten.cyl Y (S.toOp _ (S.clipMore p))))) p ≤
      2 * dist (T.op.ten.lcyl B (T.op.ten.cyl Z (T.op.ten.cyl Y (T.toOp _ y)))) (e.op p) := by
  rw [← S.op.dist_map_hom (tBraid ..), ← T.op.dist_map_hom (tBraid ..),
    TensorPP.braid_lcyl, TensorPP.braid_lcyl, ← e.op.app_map]
  rw [← S.op.dist_map_hom (tAssoc ..), ← T.op.dist_map_hom (tAssoc ..),
    TensorPP.cyl_assoc, TensorPP.cyl_assoc, ← e.op.app_map]
  exact S.clipTwo_le _ e y

end OAI.NumberTheory.Langlands.WireSys
