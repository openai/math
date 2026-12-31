module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone
public import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Fixed wire
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

namespace Dialtone
variable (R : Dialtone g) (H : House g V C)
open AlignCal

/-- Knot laid on two slots. -/
def wire (x y : Noise) (k : Sb (D.B.coin ⊗ₒ D.B.coin)) : Sb (R.slot x ⊗ₒ R.slot y) :=
  (tInterchange ..).inv.push (Sb.tensor ⊤ k)

lemma braid_wire (x y : Noise) (k : Sb (D.B.coin ⊗ₒ D.B.coin)) :
    (tBraid ..).hom.push (R.wire x y k) =
      R.wire y x ((tBraid ..).hom.push k) := by
  have h : (tBraid (R.source x) (R.source y)).hom.push ⊤ = ⊤ :=
    (Mor.push_top _).trans (tBraid ..).hom_epic.range
  rw [wire,wire, ← h, ← Sb.push_tensor, ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold tInterchange slot
  strings

def half (y : Noise) (k : Sb (D.B.coin ⊗ₒ D.B.coin)) : Sb (D.B.coin ⊗ₒ R.slot y) :=
  ((tAssoc ..).inv ≫ₐ ((tBraid ..).hom ▷ₐ _) ≫ₐ (tAssoc ..).hom).push
    (Sb.tensor (⊤ : Sb (R.source y)) k)

lemma half_wire (x y : Noise) (k : Sb (D.B.coin ⊗ₒ D.B.coin)) :
    (tAssoc ..).hom.push (R.wire x y k) = Sb.tensor ⊤ (R.half y k) := by
  rw [half, ← Mor.aid_push (⊤ : Sb (R.source x)), ← Sb.push_tensor,
    ← Sb.assoc_push_tensor, Sb.top_tensor_top, wire, ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold tInterchange slot
  strings

lemma read_half (x y : Noise) (k : Sb (D.B.coin ⊗ₒ D.B.coin)) :
    ((R.slotPack x).amp (R.slot y)).read (g.star (.leaf x))
      (D.passive _ (R.half y k)) = R.wire x y k := by
  apply ((R.slotPack x).amp _).monic.push_injective
  rw [Pack.loading _ (R.leaf x) (Arc.Anchored.passive ..).formula]
  have h : ((R.slotPack x).amp (R.slot y)).load =
      (tAssoc ..).hom ≫ₐ (D.S.rel (R.s x).scene).incl ▷ₐ _ := by
    simp only [slot,slotPack, Pack.amp]; strings
  rw [h, Mor.seq_push, half_wire, Sb.push_tensor, Mor.aid_push,
    Mor.push_top, Sb.range_incl, Arc.passive]

lemma read_wire (x y : Noise) (k : Sb (D.B.coin ⊗ₒ D.B.coin)) :
    (R.pack (Badge.twins x y)).read (g.star _) (D.passive _ k) = R.wire x y k := by
  apply (R.pack (Badge.twins x y)).monic.push_injective
  rw [Pack.loading _ (R.sees _) (Arc.Anchored.passive ..).formula]
  let n := (R.s x).scene
  let d := (R.s y).scene
  have h : ((R.slotPack x).pair (R.slotPack y)).load =
      (tInterchange ..).hom ≫ₐ
        (((D.S.rel n).incl ⊗ₐ (D.S.rel d).incl) ≫ₐ (n.onPair d).hom) ▷ₐ _ := by
    simp only [slot,slotPack,Pack.pair,weave]
    unfold tInterchange
    strings
  erw [h, wire, ← Mor.seq_push, IsoA.inv_hom_seq, Sb.push_tensor, Mor.aid_push,
    Mor.seq_push, Mor.push_top, Mor.range_tensor, Sb.range_incl, Sb.range_incl, D.scene.pair]
  rfl

abbrev oneMark (D : Arc M N) := Rule.mark D.B (D.Mat .leaf) ()

lemma markFormula (D : Arc M N) : D.Formula (oneMark D) := .mark D.badge _ _

def dot (x : Noise) :=
  (R.slotPack x).read (g.star (.leaf x)) (oneMark D)

/-- Slot pair factorization. -/
lemma pair_eq (x y : Noise) :
    R.pair x y = R.wire x y D.B.knot ⊓ (R.dot x).tensor (R.dot y) := by
  rw [pair, Arc.pattern, D.embroider_pair, Arc.tie,
    Pack.read_inf _ (R.sees _), Pack.read_inf _ (R.sees _), read_wire]
  rw [Sb.tensor_eq_inf, ← Sb.tensor_top, ← Sb.top_tensor]
  unfold dot
  erw [← Pack.read_left _ (R.slotPack y) (R.leaf x) (markFormula _),
    ← Pack.read_right (R.slotPack x) _ (R.leaf y) (markFormula _)]
  erw [← (R.pack _).read_extend (R.sees _) (g.into_star (.inl (.leaf x) (.leaf y))),
    ← (R.pack _).read_extend (R.sees _) (g.into_star (.inr (.leaf x) (.leaf y)))]
  rfl

end Dialtone
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
