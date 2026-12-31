module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.Ribbon.Tie
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ScoreCost
public import OAI.CategoryTheory.Langlands.SingularAPI
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.Ribbon.Tie.TieLift

/-! Normalization of generic scores and arrows by ribbon ties. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon.Tie
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [LengthComplete R.G] {J : Ribbon R.B} {X Y A B : R.B} {x y : ℝ}
  (a : J.Tie X x A) (b : J.Tie Y y B)
  (F : Score (Sb (R.gen X))) (G : Score (Sb (R.gen Y)))

def cross : IsoA (R.gen A) (R.gen X ⊗ₒ R.gen (J.obj x)) := R.gen.iso a.iso

def dangle : Score (Sb (R.gen A)) :=
  a.cross.symm.score (F.tensor 0)

private def lastPair (J : Ribbon R.B) (x y : ℝ) :
    IsoA (R.gen (J.obj x) ⊗ₒ R.gen (J.obj y)) (R.gen (J.obj (x+y))) :=
  R.gen.iso ((J.mul x y).trans (J.changeIso rfl))

omit [LengthComplete R.G] in
private theorem cross_pair :
    (a.pair b).cross = (a.cross.tensor b.cross).trans
      ((tInterchange ..).trans ((IsoA.refl _).tensor (lastPair J x y))) := by
  apply IsoA.ext
  simp [pair, cross, IsoA.tensor, AF.iso, holdMul, tInterchange, lastPair]
  rfl

private theorem interchange {C : Ac} [Abel C] [Measured C] [LengthComplete C] [Tensor C]
    [TensorMeasured C] {W X Y Z : C} (f : Score (Sb W)) (g : Score (Sb X))
    (h : Score (Sb Y)) (k : Score (Sb Z)) :
    (tInterchange ..).score ((f.tensor g).tensor (h.tensor k)) =
      (f.tensor h).tensor (g.tensor k) := by
  have sa {A B D : C} (u : Score (Sb A)) (v : Score (Sb B)) (w : Score (Sb D)) :
      (tAssoc ..).symm.score (u.tensor (v.tensor w)) = (u.tensor v).tensor w := by
    rw [← IsoA.score_tAssoc, IsoA.symm_score_score]
  simp [tInterchange, IsoA.trans_score, IsoA.tensor_score, IsoA.score_tAssoc, sa, IsoA.score_tBraid]

private theorem project {C : Ac} [Abel C] [Measured C] [LengthComplete C] [Tensor C] [TensorMeasured C]
    {A B X Y S T P : C} (a : IsoA A (X ⊗ₒ S)) (b : IsoA B (Y ⊗ₒ T)) (p : IsoA (S ⊗ₒ T) P)
    (f : Score (Sb X)) (g : Score (Sb Y)) :
    ((a.tensor b).trans ((tInterchange ..).trans ((IsoA.refl _).tensor p))).symm.score
      ((f.tensor g).tensor 0) = (a.symm.score (f.tensor 0)).tensor (b.symm.score (g.tensor 0)) := by
  rw [← ((a.tensor b).trans ((tInterchange ..).trans ((IsoA.refl _).tensor p))).symm_score_score
          ((a.symm.score (f.tensor 0)).tensor (b.symm.score (g.tensor 0))),
    IsoA.trans_score, IsoA.trans_score, IsoA.tensor_score, IsoA.score_symm_score, IsoA.score_symm_score,
    interchange, IsoA.tensor_score, IsoA.refl_score]
  simp [Score.tensor, IsoA.score]

theorem dangle_pair :
   (a.pair b).dangle (F.tensor G) = (a.dangle F).tensor (b.dangle G) := by
  unfold dangle
  rw [cross_pair]
  exact project _ _ _ _ _

theorem dangle_zero : a.dangle 0 = 0 := by
  simp [dangle, Score.tensor, IsoA.score]

theorem dangle_refl (J : Ribbon R.B) (x : ℝ) :
    (refl J X x).dangle F = F.tensor 0 := by
  unfold dangle
  rw [show (refl J X x).cross.symm = IsoA.refl _ from IsoA.ext (R.gen.map_aid (J.hold X x)),
    IsoA.refl_score]
  rfl

end OAI.NumberTheory.Langlands.Ribbon.Tie
end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon.Tie

open CategoryTheory.Langlands
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {J : Ribbon R.B} {X Y A B : R.B} {x y : ℝ}
  (a : J.Tie X x A) (b : J.Tie Y y B)

variable {Z P D E : R.B} {z p : ℝ} (d : J.Tie Z z D) (e : J.Tie P p E)

private def genStamp (R : Arith) : Tensor.OnStamp (Tensor.stamp R.B) := Tensor.onStamp R.GB

private def genDrift (R : Arith) : Drift (genStamp R) :=
  Drift.strict R.gen.map R.gen.map_aid R.gen.map_seq (R.gen_map_tMap)
    R.gen_map_tAssoc_hom R.gen_map_tAssoc_inv R.gen_map_tBraid_hom

/-- Generic normalization. -/
def wave (f : Mor (R.gen X) (R.gen Y)) : Mor (R.gen A) (R.gen B) :=
  a.cross.hom ≫ₐ (f ⊗ₐ R.gen.map (J.change x y)) ≫ₐ b.cross.inv

theorem wave_map (f : Mor X Y) :
    a.wave b (R.gen.map f) = R.gen.map (a.nor b f) :=
  a.over_map b (genDrift R) f

theorem wave_add (f g) : a.wave b (f+g) = a.wave b f + a.wave b g :=
  a.over_add b (genDrift R) f g

theorem wave_seq (h : x = y) (f g) :
    a.wave d (f ≫ₐ g) = a.wave b f ≫ₐ b.wave d g :=
  a.over_seq b d (genDrift R) h f g

theorem wave_pair (hx : x = z) (hy : y = p) (f g) :
    (a.pair b).wave (d.pair e) (f ⊗ₐ g) = a.wave d f ⊗ₐ b.wave e g :=
  a.over_pair b d e (genDrift R) hx hy f g

variable [LengthComplete R.G] [SingAPI R.G]
open MeasureTheory

theorem wave_law (F G) (h : x = y) (f) :
    singLaw (a.dangle F) (b.dangle G) (a.wave b f) =
    ENNReal.ofReal (Bundle.rank (J.obj x)) • singLaw F G f := by
  subst y
  have h := singLaw_iso (F.tensor 0) (G.tensor 0) a.cross.symm b.cross.symm
                (f ⊗ₐ R.gen.map (J.change x x))
  refine h.trans ?_
  rw [J.change_self, R.gen.map_aid, singLaw_tensor]
  simp [Score.zero_def, singLaw_const]

  rw [Measure.conv_comm, Measure.conv_smul_left, Measure.dirac_zero_conv]
  rfl

end OAI.NumberTheory.Langlands.Ribbon.Tie
