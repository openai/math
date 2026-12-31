module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Captain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Season.Viewers
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Flag

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {ρ : Type} [Finite ρ]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}

namespace Season
variable [CarryAPI R.toGround] [ReelLegible R]
    {s : Season A B d d' i E f g a b}

variable {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {x : Input S i a} {x' : Input T i b}
    {u : Plan (A.usingLabels B.D) d i j e x} {v : Plan B d' i j e' x'}

variable {I : Interval}

open Space

variable [R.Valid] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]

variable {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
    (c : Compact (A.usingLabels B.D) d i j e)
    (ga : ((A.usingLabels B.D).alcove d).Scaffold)
    (gc : E.chart.Scaffold) (pg : p.Good)

include c ga gc pg

set_option backward.isDefEq.respectTransparency.types false in
theorem lifted (port : B.D.Portrait)
    {l : s.left.Pass u} (h : l.inward.Flagged p) (v : Plan B d' i j e' x') (z) :
    shipped p i j e (MarkCH.inject B.D.stepRep x z) =
    l.place.offer.fare E.chart z := by
  obtain ⟨P,t,K,q,rfl⟩ := s.hears u v port z
  let F := s.coherent.offer l.place
  rw [(q.menu _).printed_germ F gc (s.coherent.fine port _) t]
  let z := MarkCH.inject B.D.stepRep x (P.step t)
  obtain ⟨T,eT⟩ : ∃ T : E.chart.Spot → ℂ, shipped p i j e z = T :=
    ⟨_,(Quotient.out_eq _).symm⟩
  rw [show shipped _ _ _ _ (MarkCH.inject _ _ _) = _ from eT]
  apply Germ.coe_eq.mpr
  apply (ChartBook.in_season _).mpr
  let := ga.ample
  obtain ⟨X,x,b,m,j⟩ := (ga.active.and
    ((c.cooks u q.menuLeft).and
      ((c.ship ga pg u q.menuLeft t eT).and
        (eventually_all.mpr (Wing.Pass.marks ga h q.rowsLeft 0 (K := K)))))).exists
  obtain ⟨A⟩ := b x
  filter_upwards [m,pg.launch x,(q.menu _).serves F gc] with Y g leg ok y M
  obtain ⟨B⟩ := ok y
  obtain ⟨i,r⟩ := leg y
  rw [g A i r M,(q.menu _).see F B, ← l.lift.samePlate q.rowsLeft B]
  unfold Offer.plate
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Dock.load, Function.comp_apply]
  rw [← j k i r A B, Quote.Leg.script_after]

  rfl

/-- In particular, all (even unflagged) sleeve lifts recover
the exact canonical freight price. -/
theorem arrived [Subsingleton R.I] [HomeAPI R]
    (a0 : (A.usingLabels B.D).WTReady) (hd : d.Valid)
    (board : s.left.Boarding p) (l : s.left.Pass u)
    (v : Plan B d' i j e' x') (z) :
    shipped p i j e (MarkCH.inject B.D.stepRep x z) =
    l.place.offer.fare E.chart z := by
  obtain ⟨t,h⟩ := board.flagged a0 hd l.reaches
  rw [lifted c ga gc pg a0.portrait h v z,
    s.coherent.fare_law gc a0.portrait t.place l.place l.place 0 (by simp)]
  simp

theorem close [Subsingleton R.I] [HomeAPI R] [PlateauAPI R]
    (good : (charged R).Good B) (gb : (B.alcove d').Scaffold)
    (a0 : (A.usingLabels B.D).WTReady) (hd : d.Valid)
    (r : B.WTReady) (hd' : d'.Valid)
    (w : (B.chamber d').Into E g)
    (board : s.left.Boarding p)
    (cmp : s.Compares I e e' x x')
    (le : u.year ≤ s.left.year) (le' : v.year ≤ s.right.year)
    (z) :
    E.chart.Close I
      (shipped p i j e (MarkCH.inject B.D.stepRep x z))
      (w.enlarge r.body hd' (measure B d' i j e' (MarkCH.inject B.D.stepRep x' z))) := by
  obtain ⟨l,h⟩ := board.flagged a0 hd le
  obtain ⟨q⟩ := s.right.board v r hd' le'
  rw [lifted c ga gc pg a0.portrait h v z]
  exact transfer gc cmp l q good gb r hd' w z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Season
