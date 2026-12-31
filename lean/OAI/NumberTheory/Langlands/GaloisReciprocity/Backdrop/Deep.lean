module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Piece
public import OAI.NumberTheory.Langlands.FundamentalCurve.DeepDiagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Through criterion by diagonal covering
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open ArithmeticIntersections FundamentalCurve Filter Tower
open scoped Topology

variable {B : Base} [B.Valid] [B.R.Ambient] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (c : Backdrop T) [c.Valid] (A : T.Atlas) [A.Valid] [A.Unit]
    [ActiveTapeAPI]
    {J : Type} [Finite J] {x y : J} (r : T.Active y) [r.Valid]

theorem kiln_slot_rational {F : Profile c.sky.G} (hf : c.sky.Regular F)
    {w : ℝ} (hw : 0 ≤ w) (hm : F.mass < w) :
    (r.F.bundle (A.wire hw)).Rational (r.cut (A.kernel y hw (F.pull c.q.proj))) := by
  rw [← Arith.Bundle.d_ne_bot, r.d_cut, A.d_kernel, ← c.kiln_post]
  intro he
  have h := c.seat_height A F hm
  change ((c.seat A).t.T w).d _ = ⊥ at he
  rw [he, EReal.neg_bot, ← EReal.coe_ennreal_toReal hf.2, ← EReal.coe_add] at h
  exact (EReal.coe_ne_top _) h.symm

variable {r}

theorem kiln_deep [DeepDiagonalAPI] (δ : r.Diagonal) [δ.Good] (hne : x ≠ y)
    {F G : Profile c.sky.G} {b f : Profile T.K} {w : ℝ} (hw : 0 ≤ w)
    (h : (Level.lie c.q).CoversDiagonal F G b)
    (hg : c.sky.Regular G) (hm : G.mass < w)
    (hf : f ≤ G.pull c.q.proj) :
    δ.Through x hne A (F.pull c.q.proj) b f hw := by
  have hker (i : J) (X : Profile c.sky.G) :
      (A.isTape.lie c.q).prodKernel i hw X = A.kernel i hw (X.pull c.q.proj) := by
    unfold Atlas.kernel
    rw [← c.kiln_post]
    rfl
  have ht := δ.deep.through x hne (A.isTape.lie c.q) h hw
  dsimp only at ht
  rw [hker, hker] at ht
  have hr := c.kiln_slot_rational A r hg hw hm
  dsimp only [Active.Diagonal.Through]
  exact fun hr' => (ht hr).trans (sup_le_sup ((hr.sat_le_sat hr').mpr
    (r.cut_le_cut.mpr (A.kernel_antitone y hw hf))) le_rfl)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
