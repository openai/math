module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Sounding
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody

/-! # Chord clearance -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}
variable {c : Alto B i} {V : Finset c.K.Places} {e : ℝ}
    {t : Fin d → ℝ} (s : c.chart.Slide ct U V e)

lemma slide_stay (ht : N.Level i.val t) (bow : ∀ n, Bowed (s.x n) t) :
    ∃ a g,
      Stay T.lustre i t (c.a.values (s.coord T)) a g ∧
        ∀ j h, ∃ b, T.generic (g j h) = U.cls b ∧
          ∀ᶠ n in U.f, ‖b n‖ ≤ Real.exp (-t j) := by
  choose b straight size using bow
  have soft (j : Fin d) (h : j < i) :
      ∃ g, T.generic g = U.cls fun n => b n j :=
    (T.gen_mem _).mpr ((F.soft_cls ..).mpr fun _ r => .of_forall fun n =>
      ((size n _ h).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht.nonneg j)))).trans r.le)
  choose g ge using soft
  refine ⟨s.reg T c.foot, g,⟨?_,fun j h =>
    le_of_tendsto' (T.lustre_lim (ge j h)) (fun n => size n _ h),?_⟩,
    fun j h => ⟨_,ge j h,.of_forall fun n => size n _ h⟩⟩
  · intro j h
    apply T.gen_inj
    rw [map_mul,ge]
    refine (s.generic_coord T (c.a.wire.val j)).trans ?_
    change _ = _ * T.generic (s.mist.reg T c.foot)
    rw [s.mist.generic_reg,U.cls_mul]
    apply U.cls_eq.mpr
    refine .of_forall fun n => ?_
    change (F.eval (s.z n)).app ((s.x n).y _) = _
    rw [straight n j h,map_mul,F.eval_evalReg,AlgHom.commutes]
    rfl
  · rw [← T.spec_zero_iff,map_sub]
    exact sub_eq_zero.mpr (ConcreteCategory.congr_hom (s.spec_coord T) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
