module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineProper
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Affine.PairInduction
public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReachOps
import OAI.NumberTheory.Transcendence.Geo.Gauge.Propagate
import OAI.NumberTheory.Transcendence.Geo.Gauge.PairCover

/-! # All Nori systems are affinely reachable
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups

local notation "s" => algebraMap ℚ ℂ
local notation "τ" => GSys.tate s
local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

variable {Y : GSys s n}

private lemma dual_proper [Resolution] (pd : GaugePD) (hy : Reach Y) :
    ProperReach Y.dual := by
  obtain ⟨d,i,t,A,ha,_,_,_,a,h⟩ := hy
  have hd := ha.nonneg
  lift d to ℕ using hd
  have := ha.affine
  obtain ⟨M,hM,-⟩ := Resolution.compactifyAffine A.π ha.smooth
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let X : SNC ℚ :=
    { bar := ⟨M.Y,M.π⟩
      Label := Fin M.n
      D := M.V
      snc := M.snc
      projective := hM
      U := A
      j := ⟨M.j,M.over⟩
      openImm := M.openImm
      range := M.range }
  refine ⟨X,d,2*d-i,d + -t,ha,?_⟩
  intro D f hf m _ _ b
  have hp : SFT.PDPair f X.j d :=
    ⟨hf,inferInstance,ha.smooth,fun x => Int.ofNat_inj.mp (ha.dim x)⟩
  refine h.dual.trans ?_
  rw [RSys.dual_tateTwist, RSys.tateTwist_add]
  exact (pd hp (by omega) a b).tateTwist τ (-t)

theorem ReachableProper.assemblyStep [Resolution] :
    GaugePD → AllReachable → ReachableProper := by
  intro pd all n _ _ Y hy
  rw [← RSys.dual_dual Y]
  exact dual_proper pd (all _ _ _ Y.dual (.dual hy))

open PairVertex

variable [HBFinite] [KunB]

private lemma pair_reach (ind : PairInduction) {A D : SchFT ℚ}
    (f : D ⟶ A) [IsClosedImmersion f.hom] (i : ℤ) :
    Reach ((pair f).gsys s i ((pair f).finBBasis s i)) := by
  have base (V : PairVertex ℚ) (hv : Basic s V) : Reach (V.canon s) := by
    obtain ⟨_,_,_,_⟩ := hv
    exact Reach.subquot (Reach.twist
      (Reach.single ((single V.X).finBBasis s V.n)) V.t) (V.canon_empty s _)
  have h := ind _ _ (canon_propagates s Reach Reach.subquot) base (PairVertex.of f i 0)
  rw [← RSys.tateTwist_zero ((pair f).gsys s i _) τ]
  exact h

private lemma proper_reach (ind : PairInduction) (hy : ProperReach Y) : Reach Y := by
  obtain ⟨X,_,i,t,-,h⟩ := hy
  exact Reach.subquot
    (Reach.twist (pair_reach ind (X.bar.closedImm _) i) t)
    (h _ X.j.truePair_vanishingIdeal _)

theorem AllReachable.assemblyStep [Resolution] :
    PairInduction → Padding → CellCover → GaugePD → AllReachable := by
  intro ind pad cover pd
  have hs : Reach.SumClosed :=
    { unit := Reach.unit
      sum := fun h h' => Reach.sum pad h h'
      subquot := fun h h' => Reach.subquot h' h }
  refine RSys.Pred.generate_le ?_
    { unit := hs.unit
      sum := fun ⦃_ _⦄ _ _ _ _ ⦃_ _⦄ h h' => hs.sum h h'
      tens := fun ⦃_ _⦄ _ _ _ _ ⦃_ _⦄ h h' => Reach.tens h h'
      dual := fun ⦃_⦄ _ _ ⦃_⦄ h => proper_reach ind (dual_proper pd h)
      subquotient := fun ⦃_ _⦄ _ _ _ _ ⦃_ _⦄ h h' => hs.subquot h' h }
  rintro n _ _ _ ⟨X,i,b,rfl⟩
  exact gsys_of_pair s cover hs (fun f _ i => pair_reach ind f i) X i b

end OAI.NumberTheory.Transcendence.TopAffine
