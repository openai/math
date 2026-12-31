module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Atrium
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.FogCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FirmProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Firm.Gravity
import OAI.NumberTheory.Langlands.HassePure

/-! # Atrium setup -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
    {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
    {d : ℕ} {H : Hasse s d}

lemma Hasse.BasicCut.welcome (h : H.BasicCut) (high : S.Altitude O.level) :
    H.Welcoming := by
  intro i hi x _ hn
  refine ⟨_ ⊓ fullyBasic _,inf_le_left,fullyBasic_compact high inf_le_right,
    fun y hy sp => ⟨hy,?_⟩⟩
  by_contra n
  exact hn (h i hi y hy n ⟨sp.mem_closure,root_fullyBasic x _⟩)

theorem atrium [NeZero O.level]
    [ChartDimAPI R.k] [MeadowQP R.toGround] [LandAPI S]
    (v : Y.Firm d) (sel : Y.Selects s) (high : S.Altitude O.level)
    (p : H.Proper (S.overhead O.level)) (w : H.Welcoming) :
    Atrium H := by
  refine ⟨v,Shape.flightPQP.charted,v.layer.habit.chart_sp,high,sel.proper,p,?_,w⟩
  intro i hi y m
  rw [show S.overhead O.level + 1 = S.overhead O.level + d - i.val by omega]
  exact p.pure v.sp (v.HasDim_sel sel) i.castSucc y m

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
