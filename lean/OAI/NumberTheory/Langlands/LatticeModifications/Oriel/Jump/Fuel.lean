module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Jump.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
public import OAI.NumberTheory.Langlands.PaymentCollect

/-!
# Gap identity
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel
open _root_.CategoryTheory DG Emission

set_option backward.isDefEq.lazyProjDelta false

namespace Jump
open PIT Lab Supply XP

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
  {b : U.Branch V} {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {F : Face} {a : ℚ} {m : S.Records} {n : T.Records}
  {k : Shift x b y} {t : Narrow x} {u : Narrow y} {r : ℝ}
  {c : Seal.Mode}

open EyeYear

variable [Atlas] [BureauAPI] {w : (x.scene U F m).seed.Obj} {w' : (y.scene V F n).seed.Obj}
    {z : ℚ} {g : (y.venue V c F n).C.Obj → ℂ}

theorem Moves.gap_collect (h : Moves k t u a c w w')
    (ht : t.Backed U F a m p s) (hu : u.Backed V F a n q s)
    (hc : c.up) (hz : 0 ≤ z) (hg : IsCharge (C := (y.venue V c F n).C.triCat) g) :
    gap x U p s c F m w (brow t m z) (((bareDepot K c).emit k F m n).collect r g) =
      r⁻¹ • gap y V q s c F n w' (brow u n z) g := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨B, f, hf⟩ := (Atlas.paid ht).create hc c w z hz
  have hx := hf.carve ht
  have hy := (hi hf).carve hu
  refine (hx.gap_eq (hg.collect _ _)).trans
    (Eq.trans ?_ (congrArg _ (hy.gap_eq hg).symm))
  rw [DMap.collect_apply, DMap.collect_apply, smul_sub, hg.iso i]

variable [SnapLaw]
variable [BookLaw] [Price.InitialAPI] [SealLaw]
  [Service] [HallLaw] [BareLaw]
variable [OpenWater] [HarborCore] [Bare.Hand]
    [SwitchgearAPI] [Illumination] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [PairMintLaw] [Forge.DialLaw]

theorem shine_gap (h : Shine k p q s F a t u m n r)
    (hc : c.up) (ow : Ordinary w)
    (hz : 0 ≤ z) (hg : IsCharge (C := (y.venue V c F n).C.triCat) g) :
    ∃ w' : (y.scene V F n).seed.Obj, Ordinary w' ∧
      gap x U p s c F m w (brow t m z) (((bareDepot K c).emit k F m n).collect r g) =
        r⁻¹ • gap y V q s c F n w' (brow u n z) g := by
  obtain ⟨w', ow', -, hh⟩ := shine_moves_some h hc ow
  exact ⟨w', ow', hh.gap_collect h.left h.right hc hz hg⟩


end Jump
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
