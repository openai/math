module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TailAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.SettlementTail

/-!
# Paying the ask

Analogue of `SettlementTail`'s local estimate using dispatch sales.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter _root_.Topology Set Sampling Wall AG

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

private lemma pierSale [HaveLandings] {T} {ω : ℝ}
    (sale : DispatchSale (C := C) (patch := (l.setting B).plaques) T ω) :
    (pier T).Sells Poster.area Q.dim ω :=
  sale.sells _ rfl rfl (fun _ => And.left) (fun c =>
    ordinaryTame.canvas T c (fun _ _ _ => univ) (fun _ _ _ => Filter.univ_mem)
      (fun _ => ∅) (by simp))

private lemma exact_budget {X : Type*} [Lattice X] [Ranked X] [Lowers X]
    {x y : X} {k b : ℝ} (h : ∀ ε > 0, TailLE x y (k * (b + ε))) :
    TailLE x y (k * b) := by
  intro t ht
  rw [← add_zero b]
  refine ge_of_tendsto
    ((show Continuous (fun ε => t * (k * (b + ε))) by fun_prop).continuousWithinAt
      (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he using h ε he t ht

namespace Statute.Warrant
variable {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {O : Layer Q} {M : Farm O}
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {s : Statute M C}
  {r : Station I l y} {a : Badges} {v : Viewport U}
  {P : Surface (U.Sky (r.poses a)) A}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots}
  {L : EPicR M.special.gd}

local notation "wd" => s.ward r U a w hv L

public theorem tail_ask [HaveLandings] [HaveLayout]
    (h : s.Warrant r a v P w hv L)
    {D} (good : w.Sound r U a hv D)
    {d e J} (ask : s.Ask L d e (s.charge d e J)) :
    TailLE ((wd).tab P D d) ((wd).tab P D e) ((wd).bill J d e) := by
  obtain ⟨_, hf, k⟩ := h.eligible
  obtain ⟨N, act⟩ := activeLayout k.valid
  have rich : P.Rich ((w.roll r a hv C (ordinary l B) .ord).country U) := by
    rw [owl_in]; exact h.richIn
  have bill : (wd).bill J d e =
      factor r a a.slots * 1 ^ Q.dim * s.charge d e J := by
    rw [factor, card_pegboard hv k.sees, one_pow, mul_one, charge, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]; rfl
  rw [bill, h.settled good, ← h.proper.bid_in h.richIn d, ← h.proper.bid_in h.richIn e]
  apply tail_of_lower (Registry.bid_finite_tail rich (h.proper.cap d))
  intro m mp
  rw [Registry.lower_bid rich (h.proper.cap d) mp.le]
  refine exact_budget fun ε ep => ?_
  obtain ⟨T, sale, flash⟩ := ask hf m ε mp ep
  rw [h.proper.shave_post] at flash
  obtain ⟨c, st, rd, re⟩ := h.proper.scope hf (d + s.flat (-m)) e
  have law := k.cash.toll _ _ T 1 c one_pos N act st rd re
    (h.proper.trap hf _) sale.ball flash
  rw [← h.proper.shave_post] at law
  exact law.tail (k.toTreasurer.bankable act k.sees) (pierSale sale)
    ((h.proper.cap d).drop m) zero_le_one (Registry.strikes_bid rich (h.proper.cap e)) rich

end Statute.Warrant
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
