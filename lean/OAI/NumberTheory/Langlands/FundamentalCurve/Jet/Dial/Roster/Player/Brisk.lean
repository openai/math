module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.RigReady
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Wide
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder.Live
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Efficiency
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder.LadderMix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# After crossing: colength bound on the two images

`crossed_cost`: apply efficiency to joint cut in the amplified ladder (live by radial
naturality and visibility); ideal colength estimated up to excess (`billed`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "J" => r.arrayJet B w C Y
variable {U : ∀ w, (r.S B w).Cut}

lemma joint_live (live : (r.ladder B).Live U) :
    ((r.ladder B).amp C).Live (fun w => r.arrayJet B w C Y ⊔ col (U w)) where
  vis w := (h.jet_rational B w).visible.sup ((live.vis w).left C)
  fixed := by
    intro p u w hp le
    change ((C.tensor (r.S B u)).map (C.tensor (r.S B w)) (C.obj ◁ₐ r.rad B p u w)).push _ = _
    rw [Bundle.map_tensor, Bundle.map_aid, Mor.push_sup]
    change (C.gen ◁ₐ r.radial B p u w).push _ ⊔ (C.gen ◁ₐ r.radial B p u w).push _ = _
    rw [h.jet_rad hp le]
    congr 1
    rw [← show (r.radial B p u w).push (U u) = U w from live.fixed hp le]
    rw [← Sb.top_tensor, ← Sb.top_tensor,Sb.push_tensor,Mor.aid_push]

variable {p : Nat.Primes} {j : ℤ} {a b : ℝ} (hp : p ∈ r.motion.retained)
variable (cr : Cross p j B B' a b)
include hp cr

local notation "J₁" => P.sp p a b (C.tensor (r.S B' w)) (r.arrayJet B' w C Y)
local notation "col₁" => Place.rgt (P.place p) a b C (r.S B' w)
local notation "k" => r.cross B B' w p a b
local notation "K" => Place.rgtMap (P.place p) C (r.S B w) (r.S B' w) (r.cross B B' w p a b)
local notation "N" => Mor.push (r.cross B B' w p a b) (P.sp p a b (r.S B w) (U w))

lemma jet_through : (K).push (P.sp p a b T J) = J₁ := by
  rw [Place.rgtMap,Mor.seq_push,Mor.seq_push]
  change ((P.place p).rgtComb a b C (r.S B' w)).hom.push
    ((C.obj ◁ₐ k).push ((P.spec p).spTensor a b C S₀ J)) = _
  rw [h.jet_cross hp cr]
  change ((P.place p).rgtComb a b C (r.S B' w)).hom.push
    (((P.place p).rgtComb a b C (r.S B' w)).inv.push J₁) = _
  rw [← Mor.seq_push,IsoA.inv_hom,Mor.aid_push]

variable {z : ℝ} (hz : 0 ≤ z) (dep : b - a ≤ B'.lowerDepth p z)
include hz dep

lemma kills :
    (P.reduce p a b).map (r.rad B p (w-z) w) ≫ₐ k = 0 :=
  h.ready.cross_zap hp cr (sub_le_self w hz) (by rwa [sub_sub_cancel])

lemma kills_amp :
    (P.reduce p a b).map (C.obj ◁ₐ r.rad B p (w-z) w) ≫ₐ K = 0 := by
  rw [← (P.place p).rgtMap_reduce a b C (r.S B (w-z)) S₀, ← Place.rgtMap_seq]
  change (P.place p).rgtMap C _ _ ((P.reduce p a b).map (r.rad B p (w-z) w) ≫ₐ k) = _
  rw [h.kills hp cr hz dep]
  simp [Place.rgtMap]

variable [LengthComplete R.G] [HaveTapeDepth]

lemma crossed_bound (u : (r.ladder B).Live U) :
    rk N ≤ z * B.band.upper * rk (U w) := by
  simpa only [sub_sub_cancel] using
    (h.ready.sound B).rk_image hp (sub_le_self w hz) cr.le (h.kills hp cr hz dep) u

lemma crossed_cost (u : (r.ladder B).Live U) :
    gap ⊤ (J₁ ⊔ col₁ N) ≤ z * B.band.upper * gap ⊤ (J ⊔ col (U w)) +
      (P.spec p).excess a b T J (col (U w)) := by
  have v := h.ready.valid.places
  have := v.spec hp
  have ep : (K).Epic := by
    rw [Mor.epic_iff_range,Place.rgtMap_range,(h.ready.cross_epic hp cr w).range,Place.rgt_top]
  have through : (K).push (P.sp p a b T (col (U w))) = col₁ N := by
    rw [← Sb.top_tensor,PrimePlaces.sp,Specialization.sp_rgt,Place.rgtMap_push]
  rw [← through, ← h.jet_through hp cr]
  refine (billed v hp K J _).trans (add_le_add ?_ le_rfl)
  simpa only [sub_sub_cancel] using
    ((h.ready.sound B).amp C).corank hp (sub_le_self w hz) cr.le
      (h.kills_amp hp cr hz dep) (h.joint_live u) ep

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
