module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Loss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Strictness by tensor-square-zero pole and its transport
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve
open scoped Ac

variable {R S : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen} {b : ℝ}

structure Bright (A B : R.Bundle) (f : Mor A.gen B.gen) (b : ℝ) : Prop where
  rat : A.Rat B f
  height : R.deg (loss A B f) ≤ b
  square : IsZeroA (loss A B f ⊗ₒ loss A B f)

theorem strict (hf : A.Rat B f) (h : IsZeroA (loss A B f ⊗ₒ loss A B f)) :
    A.Strict B f :=
  ⟨hf, fun x => ⟨hf, mul_self_eq_zero.mp ((x.tensor ..).symm.trans (x.read.isZero h))⟩⟩

theorem Bright.strict (hf : Bright A B f b) : A.Strict B f := Roof.strict hf.rat hf.square

variable {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
  (m : BasedMap F G) {X Y : C} {a : Mor (F.bundle X).gen (F.bundle Y).gen}

/-- The pole object on a wire is preserved by a based map. -/
theorem lossIso (ha : (F.bundle X).Rat (F.bundle Y) a) :
    Nonempty (IsoA
      (loss (G.bundle X) (G.bundle Y) (m.arrow a))
      (m.c (loss (F.bundle X) (F.bundle Y) a))) := by
  let K := (F.bundle X).domain (F.bundle Y) a
  have e := (m.ciso X).inv_epic.seq (m.exactC.rightExact.map_epic K.proj_epic)
  refine ⟨(Sb.proj_epic _).iso e ?_⟩
  rw [Sb.ker_proj, m.domain_arrow a ha, BasedAddMap.sub, IsoA.push_eq_pull, Mor.ker_seq,
    m.exactC.rightExact.sub_eq_ker_proj]

theorem height_eq (ha : (F.bundle X).Rat (F.bundle Y) a) :
    S.deg (loss (G.bundle X) (G.bundle Y) (m.arrow a)) = R.deg (loss (F.bundle X) (F.bundle Y) a) := by
  obtain ⟨e⟩ := lossIso m ha
  rw [S.deg_iso e, m.deg_eq]

theorem square_iff (ha : (F.bundle X).Rat (F.bundle Y) a) :
    IsZeroA (loss (G.bundle X) (G.bundle Y) (m.arrow a) ⊗ₒ loss (G.bundle X) (G.bundle Y) (m.arrow a)) ↔
    IsZeroA (loss (F.bundle X) (F.bundle Y) a ⊗ₒ loss (F.bundle X) (F.bundle Y) a) := by
  obtain ⟨e⟩ := lossIso m ha
  let i := (e.tensor e).trans (m.tc.mul _ _)
  exact ⟨fun h => m.faithfulC.of_map_isZero (h.of_iso i.symm),
    fun h => (m.c.map_isZero h).of_iso i⟩

theorem Bright.map (ha : Bright (F.bundle X) (F.bundle Y) a b) :
    Bright (G.bundle X) (G.bundle Y) (m.arrow a) b where
  rat := m.rat_arrow a ha.rat
  height := (height_eq m ha.rat).trans_le ha.height
  square := (square_iff m ha.rat).mpr ha.square

theorem loss_deg :
    R.deg (A.domain B f).obj = A.deg - R.deg (loss A B f) :=
  (eq_sub_iff_add_eq).mpr (R.deg_exact (Sb.short _)).symm

theorem d_wire :
    (F.bundle (bip X Y)).d (F.genGraph a) = ((F.bundle X).bip (F.bundle Y)).d a.graph := by
  rw [F.genGraph_pull]
  refine (Bundle.d_map_iso _ ((F.bundle X).bip (F.bundle Y))
    (R.obj.iso (F.bipIso X Y)) _).symm.trans ?_
  exact congrArg _ ((R.gen.iso (F.bipIso X Y)).hom_isIso.epic.push_pull _)

theorem bounded (hz : (F.bundle X).deg = 0)
    (h : (↑(-b) : EReal) ≤ (F.bundle (bip X Y)).d (F.genGraph a)) :
    (F.bundle X).Rat (F.bundle Y) a ∧
    R.deg (loss (F.bundle X) (F.bundle Y) a) ≤ b := by
  rw [d_wire] at h
  have g : (F.bundle X).Rat (F.bundle Y) a :=
    Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le h).ne'
  rw [g.d_graph, loss_deg, hz, zero_sub, EReal.coe_le_coe_iff, neg_le_neg_iff] at h
  exact ⟨g,h⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
