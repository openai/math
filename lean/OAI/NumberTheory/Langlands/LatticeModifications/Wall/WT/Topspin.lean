module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Windlass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recruit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.HomeHall

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT

open _root_.CategoryTheory AG Space Filter Lamp Mint Ordnance

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)]
  [ReelBase R] [ReelLegend R]
  {σ τ : Type} [Finite τ]
  {A : Ordnance S} {r : S.Rotor} {B : Ordnance r.dst}
  {dA : Dial S σ} {dB : Dial r.dst τ}
  {f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)} {i : R.I}
  {a b : ℕ} {u v : List (Step R.n R.E)}

open Canal
variable [Finite σ]

variable [ChowCharge R.k] [Subsingleton R.I] [HomeAPI R]
    [CarryAPI R.toGround] [ReelLegible R]
    [R.Valid] [PlateauAPI R] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    [ScanAPI R] [ScreenAPI R] [DarkAPI R] [VNearAPI R.k] [ChartedAPI R.k]

variable [Wheelways R] [CrossTurn R]
    [ReelWarm R] [MarketAPI.{1} R] [CrownAPI S]

theorem roll_accord (sound : (charged R).Sound)
    (a0 : A.WTReady) (b0 : (mate A B).WTReady) (m : r.Match A (mate A B))
    (dA0 : dA.Valid) (dB0 : dB.Valid)
    (inc : (r.symm.dial dB).Includes dA f)
    (h : (r.wheel i).Ahead u v)
    (j : ℕ) (e : (S.profile i).Aux → ℕ) :
    Accord B A dA i LinearMap.id (rollFreight r A B dA dB f)
      (.scale ((R.p : ℚ)^wordDim v)) j e e
      ((MarkCH.rotation A.D.stepRep u v h.src h.dst).symm.toLinearMap) := by
  have good (n) : ∀ᶠ y : Years S n A.floor in atTop, (daily A dA i y).Hall (A.alcove dA) :=
    (bright_years _).mono fun y bl => home_hall a0 dA0 y.2.1 y.2.2 bl
  have ga := scaffold a0.body a0.body.armed dA0
  exact Convoy.accord (roll_convoy (m := m) (h := h) a0 b0 dA0 dB0 inc good e)
    b0 a0 dB0 dA0 (sound b0) (sound a0)
    (scaffold b0.body b0.body.armed dB0) ga ga
    (Wheelways.passage r h A B a0 b0 m inc).1.freight_good (.refl _)
    (fun x => MarkCH.rotation_symm_inject _ u v h.src h.dst le_rfl x)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
