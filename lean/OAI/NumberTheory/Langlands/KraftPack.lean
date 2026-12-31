module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FrameMove
import OAI.NumberTheory.Langlands.SbScoreCoherence
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.IndepPair.TensorPolarization

/-!
# Packing flag pairs
-/

public section

theorem OAI.NumberTheory.Langlands.Score2.dist_sq_pair {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F G : Score2 L) :
    dist F G ^ 2 = F.pair F + G.pair G - 2 * F.pair G :=
  Score.d2_sq F.l2 G.l2

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open MeasureTheory

variable {K : Ac} [Abel K] [Measured K] [LengthComplete K]

section

variable {U V W : K} (e : IsoA U V) (f g : Score2 (Sb U))

theorem carry_refl : carry (.refl U) f = f :=
  Score2.toScore_injective (IsoA.refl_score _)

theorem carry_trans (e' : IsoA V W) :
    carry (e.trans e') f = carry e' (carry e f) :=
  Score2.toScore_injective (e.trans_score _ _)

theorem carry_symm_carry : carry e.symm (carry e f) = f :=
  Score2.toScore_injective (e.symm_score_score _)

theorem carry_carry_symm (g : Score2 (Sb V)) : carry e (carry e.symm g) = g :=
  carry_symm_carry e.symm g

theorem carry_zero : carry e 0 = 0 :=
  Score2.toScore_injective (e.rankHom.mapScore_zero)

theorem carry_add : carry e (f+g) = carry e f + carry e g :=
  Score2.toScore_injective (e.rankHom.mapScore_add _ _)

theorem carry_scale (a : ℝ) : carry e (f.scale a) = (carry e f).scale a :=
  Score2.toScore_injective (e.rankHom.mapScore_scale _ a)

theorem dist_carry : dist (carry e f) (carry e g) = dist f g :=
  (e.rankHom.dist_mapScore2 f g).trans (by simp)

theorem mean_carry : (carry e f).mean = f.mean :=
  e.mean_score _

theorem pair_carry : (carry e f).pair (carry e g) = f.pair g :=
  (e.rankHom.pair_mapScore _ _).trans (one_mul _)

theorem law_carry : (carry e f).law = f.law :=
  (e.rankHom.law_mapScore _).trans (by simp)

theorem pairLaw_carry : (carry e f).pairLaw (carry e g) = f.pairLaw g :=
  (e.rankHom.pairLaw_mapScore _ _).trans (by simp)

variable [Tensor K] [TensorMeasured K]

theorem carry_tensor {Z : K} (e' : IsoA W Z) (g : Score2 (Sb W)) :
    carry (e.tensor e') (f.tensor g) = (carry e f).tensor (carry e' g) :=
  Score2.toScore_injective (Score.tensor_nat _ _ e e')

theorem carry_assoc (g : Score2 (Sb V)) (h : Score2 (Sb W)) :
    carry (tAssoc U V W) ((f.tensor g).tensor h) = f.tensor (g.tensor h) :=
  Score2.toScore_injective (Score.tensor_assoc ..)

theorem carry_braid (g : Score2 (Sb V)) :
    carry (tBraid U V) (f.tensor g) = g.tensor f :=
  Score2.toScore_injective (Score.tensor_comm ..)

end

variable [Tensor K] [TensorMeasured K] {I : Type} {c : Clock I}

namespace Frame

variable {F : Frame c K} {X Y Z : PureWire c} (f f' : F.Flag X) (g g' : F.Flag Y)

theorem law_pack : (F.pack X Y f g).law = f.law ∗ g.law := by
  rw [pack, law_carry]
  rw [Score2.tensor, IndepPair.toScore_tensor2, IndepPair.law_tensor]
  rfl

theorem pairLaw_pack :
    (F.pack X Y f g).pairLaw (F.pack X Y f' g') = f.pairLaw f' ∗ g.pairLaw g' := by
  rw [pack, pack, pairLaw_carry]
  simp only [Score2.tensor, IndepPair.toScore_tensor2, IndepPair.pairLaw_tensor]
  rfl

theorem pack_add :
    F.pack X Y (f + f') (g + g') = F.pack X Y f g + F.pack X Y f' g' := by
  unfold pack
  rw [← carry_add]
  simp only [Score2.tensor, IndepPair.tensor2_add]

theorem pack_scale (a : ℝ) :
    F.pack X Y (f.scale a) (g.scale a) = (F.pack X Y f g).scale a := by
  rw [pack, pack, ← carry_scale]
  simp only [Score2.tensor, IndepPair.tensor2_scale]

theorem pack_split : F.pack X Y f g = F.left X Y f + F.right X Y g := by
  rw [pack, left, right, Score2.tensor_def, carry_add]

theorem pack_zero (Y : PureWire c) : F.pack X Y f 0 = F.left X Y f := by
  rw [pack, Score2.tensor, IndepPair.tensor2_zero]
  rfl

theorem zero_pack (X : PureWire c) : F.pack X Y 0 g = F.right X Y g := by
  rw [pack, Score2.tensor, IndepPair.zero_tensor2]
  rfl

theorem pack_zero_zero (F : Frame c K) (X Y) : F.pack X Y 0 0 = 0 := by
  rw [pack_zero, left]
  have z : (0 : Score2 (Sb (F X))).cyl (F Y) = 0 :=
    Score2.toScore_injective ((Sb.pair (F X) (F Y)).leftHom.mapScore_zero)
  rw [z, carry_zero]

theorem continuous_pack (F : Frame c K) (X Y) :
    Continuous (fun z : F.Flag X × F.Flag Y => F.pack X Y z.1 z.2) := by
  simp only [pack, carry, Score2.tensor]
  exact (carryRank (F.mul X Y)).continuous_mapScore2.comp
    ((Sb.pair (F X) (F Y)).continuous_tensor2)

namespace Law

variable (h : F.Law)

/-- Naturality of packing. -/
theorem pack_nat {X' Y'} (e : F.Iso X X') (d : F.Iso Y Y') :
    carry (h.tensor e d).toIsoA (F.pack X Y f g) =
      F.pack X' Y' (carry e.toIsoA f) (carry d.toIsoA g) := by
  unfold pack
  change carry ((F.mul X Y).symm.trans
    ((e.toIsoA.tensor d.toIsoA).trans (F.mul X' Y'))) _ = _
  rw [carry_trans, carry_symm_carry, carry_trans, carry_tensor]

theorem pack_braid :
    carry (h.braidIso X Y).toIsoA (F.pack X Y f g) = F.pack Y X g f := by
  have e : (F.mul X Y).trans (h.braidIso X Y).toIsoA =
      (tBraid _ _).trans (F.mul Y X) := IsoA.ext (h.braid ..)
  rw [pack, pack, ← carry_trans, e, carry_trans, carry_braid]

theorem pack_assoc (k : F.Flag Z) :
    carry (h.assocIso X Y Z).toIsoA (F.pack _ _ (F.pack X Y f g) k) =
      F.pack _ _ f (F.pack Y Z g k) := by
  have e : ((F.mul X Y).tensor (.refl (F Z))).trans
      ((F.mul _ _).trans (h.assocIso X Y Z).toIsoA) =
      (tAssoc _ _ _).trans
        (((IsoA.refl (F X)).tensor (F.mul Y Z)).trans (F.mul _ _)) :=
    IsoA.ext (h.assoc ..)
  apply_fun fun i => carry i ((f.tensor g).tensor k) at e
  simpa only [carry_trans, carry_tensor, carry_assoc, carry_refl, pack] using e

end Law

namespace Valid

variable (h : F.Valid)
include h

theorem mean_pack :
    (F.pack X Y f g).mean = Y.mass * f.mean + X.mass * g.mean := by
  rw [pack, mean_carry, Score2.mean_tensor, h.len_obj, h.len_obj]

theorem pair_pack :
    (F.pack X Y f g).pair (F.pack X Y f' g') =
      Y.mass * f.pair f' + X.mass * g.pair g' + f.mean * g'.mean + f'.mean * g.mean := by
  rw [pack, pack, pair_carry]
  simp only [Score2.tensor, IndepPair.toScore_tensor2]
  rw [IndepPair.pair_tensor _ f.l2 g.l2 f'.l2 g'.l2, Sb.rk_top, Sb.rk_top,
    h.len_obj, h.len_obj]

theorem dist_sq_pack :
    dist (F.pack X Y f g) (F.pack X Y f' g') ^ 2 =
      Y.mass * dist f f' ^ 2 + X.mass * dist g g' ^ 2 +
        2 * (f.mean - f'.mean) * (g.mean - g'.mean) := by
  simp only [Score2.dist_sq_pair, h.pair_pack]
  ring

theorem dist_pack_left :
    dist (F.pack X Y f g) (F.pack X Y f' g) = Real.sqrt Y.mass * dist f f' := by
  unfold pack Score2.tensor
  rw [dist_carry, IndepPair.dist_tensor2_left, Sb.rk_top, h.len_obj]

theorem dist_pack_right :
    dist (F.pack X Y f g) (F.pack X Y f g') = Real.sqrt X.mass * dist g g' := by
  unfold pack Score2.tensor
  rw [dist_carry, IndepPair.dist_tensor2_right, Sb.rk_top, h.len_obj]

end Valid
end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
