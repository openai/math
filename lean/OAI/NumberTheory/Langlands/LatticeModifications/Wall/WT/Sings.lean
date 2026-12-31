module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ballad
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.OverHallAPI.HallAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Swings.SwingLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recruit

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall

namespace WT
open AG Space Mint Lamp Ordnance Lab

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [Crossing R.p R.k R.n R.E] [ReelBase R] [ReelLegend R]
    {A : Ordnance S} {B : Ordnance r.dst} {F : r.Flame A}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    {E : A.Edition ρ}
    {g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {a : ℕ} {q : Years r.dst a B.floor} {y : Years S a A.floor}

open Canal Filter

lemma Harp.hall [Subsingleton R.I] [OverHallAPI R]
    {z : r.Hot} {peak : F.Meets dA dB E g f}
    {roll : r.Roll A F.M (mate A B) y.val.l q.val.l}
    (h : Harp z F peak q y roll) (ok : F.Ok) (a0 : A.WTReady) :
    (overPost E F.toHeat y.2.1 z.i roll.one_le Unit).Hall E.chart :=
  OverHallAPI.hall a0 peak.valid ok.valid.toValid peak.sends h.drape
    y.2.1 z.i _ y.2.2 h.mi h.bright

variable [LandAPI S] [ChartedAPI R.k] [Subsingleton R.I] [OverAPI R]
    [ReelWarm R] [R.Valid] [TwinAPI.{1} R] [CrossWall R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [CrownAPI S]
    [Wallways R] [HomeAPI R] [DarkAPI R] [VNearAPI R.k]
    [OverHallAPI R] [CarryAPI R.toGround]
    (z : r.Hot) (peak : F.Meets dA dB E g f)
    (a0 : A.WTReady) (b0 : (mate A B).WTReady) (dA0 : dA.Valid) (dB0 : dB.Valid)
    (ok : F.Ok) (m : r.Match A (mate A B)) (ex : r.Exact A.N)
    {o : r.Spark A} (sv : o.Valid) (t : Tide F (mate A B))

include peak a0 b0 dA0 dB0 ok m ex sv t

theorem swing_convoy (e : (S.profile z.i).Aux → ℕ) :
    Convoy B A dA z.i g (wallFreight r A B E dB f)
      .wall e e id (fun x => bounded.act z.swingCorr x) := by
  intro a l u
  obtain ⟨q,y,r,s,_,_,run,⟨h⟩⟩ := ballads z ok peak a0 b0 dA0 ex t l u
  exact ⟨_,r,s,h.boarding a0 b0 dA0 dB0 (h.hall ok a0) ok m ex sv t run,
    h.compares a0 b0 dA0 dB0 _ e⟩

variable [ReelLegible R] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)] [ScreenAPI R]

theorem swing_accord (sound : (charged R).Sound)
    (j : ℕ) (e : (S.profile z.i).Aux → ℕ) :
    Accord B A dA z.i g (wallFreight r A B E dB f) .wall j e e
      (MarkCH.act A.D.stepRep z.swingCorr) :=
  Convoy.accord (swing_convoy z peak a0 b0 dA0 dB0 ok m ex sv t e)
    b0 a0 dB0 dA0 (sound b0) (sound a0)
    (scaffold b0.body b0.body.armed dB0) (scaffold a0.body a0.body.armed dA0)
    (peak.valid.scaffold_heat a0.body a0.body.armed ok.valid.toValid peak.sends)
    (Wallways.passage z A B a0 b0 m ex sv ok t peak).1.freight_good peak.left
    (fun x => MarkCH.act_inject _ z.swingCorr x)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
