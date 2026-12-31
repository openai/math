module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

/-! Extract an underlying cut even from amplifier data. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
open scoped Ac

variable {N : Ac.{0}} [Tensor N]

private abbrev doub (S : WireSys N) {X : N} (Y Z : N.op) (p : S.pred X) :=
  S.op.ten.cyl Z (S.op.ten.cyl Y (S.toOp _ p))

/-- Input criterion (use two-factor clipping). -/
def Two (S : WireSys N) : Prop :=
  ∀ X Y Z, ∀ w : S.op.pred ((X.op ⊗ₒ Y) ⊗ₒ Z),
    ∃ p : S.pred X, ∀ T (e : S.Emb T) (x : T.pred X),
      dist (S.op.ten.cyl Z (S.op.ten.cyl Y (S.toOp _ p))) w ≤
      2 * dist (T.op.ten.cyl Z (T.op.ten.cyl Y (T.toOp _ x))) (e.op w)

variable {Ω : Store.{0}} {B : ChartBook Ω} {K : PackOn B N.op}
variable {S : WireSys N} {P : WireSys N.op} {X : N} {Y : N.op}
variable (A : S.op.Amplifier K P)

private def f (i) (w : S.op.pred ((X.op ⊗ₒ Y) ⊗ₒ K.bat i)) :=
  A.close i (S.op.map (tBraid ..).hom w)

private theorem f_dist (i) (p : S.pred X) (w : S.op.pred ((X.op ⊗ₒ Y) ⊗ₒ K.bat i)) :
    dist (f A i w) (A.base (S.op.ten.cyl Y (S.toOp _ p))) =
      dist (doub S Y _ p) w := by
  rw [dist_comm, ← A.close_lcyl i]
  unfold f
  exact ((A.hide i).dist_app _ _).trans (RankPP.dist_map_hom _ (tBraid ..) _ _)

/-- Retrieve from dressed data a passive cut whose dressing approximates the
data almost as well as any dressable passive cut even after extension. -/
theorem unpack (full : A.Full) (two : Two S) (w : P.pred (X.op ⊗ₒ Y)) :
    ∃ p : S.pred X, ∀ {T Q} (e : S.Emb T) (D : T.op.Amplifier K Q) (g : P.Emb Q),
      (∀ i {Z} (v : S.op.pred (K.bat i ⊗ₒ Z)), g (A.close i v) = D.close i (e.op v)) →
      ∀ x : T.pred X,
        dist w (A.base (S.op.ten.cyl Y (S.toOp _ p))) ≤
          2 * dist (g w) (D.base (T.op.ten.cyl Y (T.toOp _ x))) := by
  obtain ⟨i, v, rfl⟩ := full w
  let w₀ := S.op.map (tBraid ..).inv v
  obtain ⟨p, h⟩ := two _ _ _ w₀
  refine ⟨p, ?_⟩
  intro T Q e D g hg x
  rw [show A.close i v = f A i w₀ by unfold f w₀; rw [PP.map_hom_inv]]
  have commute : g (f A i w₀) = f D i (e.op w₀) := by
    unfold f
    rw [hg, RawPP.Hom.app_map]
  rw [commute, f_dist, f_dist]
  exact h T e x

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
