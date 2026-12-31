module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Couple
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Hops

/-! # Naturality on slots -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

omit [R.Ambient] in
lemma commute_of_graph {X Y Z W : R.Bundle} {f : Mor X.obj Y.obj} {g : Mor Z.obj W.obj}
    {u : Mor X.obj Z.obj} {v : Mor Y.obj W.obj}
    (h : ((X.bip Y).map (Z.bip W) (bip.map u v)).push (X.map Y f).graph ≤
      (Z.map W g).graph) : u ≫ₐ g = f ≫ₐ v := by
  rw [Bundle.map_bip_map, Mor.push_le_iff] at h
  apply X.map_injective W
  rw [X.map_seq Z, X.map_seq Y]
  apply Mor.ext
  intro x
  have := h (show bip.pair x ((X.map Y f) x) ∈ (X.map Y f).graph from by simp)
  rw [Mor.mem_pull, Mor.mem_graph] at this
  simpa using this

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

namespace Lift

variable [RelAPI]
variable (h : Lift X Y)

lemma mail_cut (w) (hf : l.SlotOK 0 f) :
    ((X.pair Y).pay w hf).Cut (fun i => (d.mail w f i).g.sub (h.rel i).sb)
      ((X.slot w f).map (Y.slot w f) (h.slot w f)).graph :=
  Bridge.socketPair_cut _ _ _ h.rel _ (h.slot_lifts w hf).recover.cut

lemma res (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) :
    X.res w hf hg ≫ₐ h.slot w g = h.slot w f ≫ₐ Y.res w hf hg := by
  apply commute_of_graph
  rw [← X.pair_res Y _ _ _ le]
  exact ((((X.pair Y).pay w hf).GenMor_mor _ _).push (h.mail_cut w hf)).mono
    (h.mail_cut w hg) (.of_forall fun i =>
      (((X.pair Y).q i).res_push (hf.all_width _) (hg.all_width _) le _).le)

lemma rad (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    X.rad p u w hf ≫ₐ h.slot w f = h.slot u f ≫ₐ Y.rad p u w hf := by
  apply commute_of_graph
  rw [← X.pair_rad Y hp le]
  exact ((((X.pair Y).pay u hf).GenMor_mor _ _).push (h.mail_cut u hf)).mono
    (h.mail_cut w hf) (.of_forall fun i => Mor.push_le_iff.mpr
      (((X.pair Y).q i).rad_pull (hf.all_width _) hp (by gcongr) _).ge)

end Lift
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
