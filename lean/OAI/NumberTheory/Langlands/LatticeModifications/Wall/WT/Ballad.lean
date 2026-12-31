module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Harp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Sailing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Convoy.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Waltz.Fete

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

abbrev wallFreight (r : S.Rattle) (A : Ordnance S) (B : Ordnance r.dst)
    (E : A.Edition ρ) (dB : Dial r.dst τ) (f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)) :=
  freight ((mate A B).alcove dB) E.chart (r.swingChord A B f) (wall r A.T).current

section
variable [LandAPI S] [ChartedAPI R.k] [Subsingleton R.I] [OverAPI R]
    [ReelWarm R] [R.Valid] [TwinAPI.{1} R] [CrossWall R] [GlowAPI R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [EAPI R.k] [CrownAPI S]

theorem ballads (z : r.Hot) (ok : F.Ok) (peak : F.Meets dA dB E g f)
    (a0 : A.WTReady) (b0 : (mate A B).WTReady) (v : dA.Valid)
    (ex : r.Exact A.N) (t : Tide F (mate A B))
    (l : Years r.dst a B.floor) (u : Years S a A.floor) :
    ∃ q y, l ≤ q ∧ u ≤ y ∧
      ∃ roll : r.Roll A F.M (mate A B) y.val.l q.val.l,
        roll.Fair F ∧ Runs (wall r A.T).current roll.arch ∧
        Nonempty (Harp z F peak q y roll) := by
  obtain ⟨q,lq,w⟩ := Years.common (eventually_ge_atTop l) (eventually_ge_atTop u)
  obtain ⟨_,⟨y,uy,et,em,rfl⟩,bl,mi,gap,s,fair,run⟩ := (w.and (S.eventually_bright.and
    ((eventually_ge_atTop F.min).and ((eventually_gt_atTop q.val.l).and
      (t q.val.l (b0.body.high.trans q.2.2)))))).exists

  exact ⟨q,y,lq,uy,s,fair,run,harps z ok peak a0 b0 v ex fair mi bl et em gap⟩

end

namespace Harp

variable [Subsingleton R.I] [HomeAPI R]
    {z : r.Hot} {peak : F.Meets dA dB E g f}
    {roll : r.Roll A F.M (mate A B) y.val.l q.val.l}
    (h : Harp z F peak q y roll)
    (a0 : A.WTReady) (b0 : (mate A B).WTReady) (dA0 : dA.Valid) (dB0 : dB.Valid)
    (hall : (overPost E F.toHeat y.2.1 z.i roll.one_le Unit).Hall E.chart)

def season : Season B A dB dA z.i E (r.swingChord A B f) g a a :=
  Waltz.season q y h.waltz hall b0 a0 dB0 dA0

theorem compares (e x) :
    (h.season a0 b0 dA0 dB0 hall).Compares .wall e e x (bounded.act z.swingCorr x) :=
  Waltz.compares q y h.waltz hall b0 a0 dB0 dA0 e x

theorem boarding [Wallways R] [DarkAPI R] [VNearAPI R.k] [ChartedAPI R.k]
    (ok : F.Ok) (m : r.Match A (mate A B)) (ex : r.Exact A.N)
    {o : r.Spark A} (sv : o.Valid) (t : Tide F (mate A B))
    (run : Runs (wall r A.T).current roll.arch) :
    (h.season a0 b0 dA0 dB0 hall).left.Boarding (wallFreight r A B E dB f) := by
  refine on_deck (Wallways.passage z A B a0 b0 m ex sv ok t peak).1 h.digs run ?_
    (Wallways.narrow (B := mate A B) m sv)
  intro K _ _ _ _ i j e
  rcases (wall r A.T).paired e with ⟨b,c,g,u,v⟩ | d
  · exact .inl ⟨b,c,congrFun g z.i,u,v⟩
  · exact .inr d

end Harp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
