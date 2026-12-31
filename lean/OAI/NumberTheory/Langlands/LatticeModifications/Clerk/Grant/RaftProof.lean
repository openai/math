module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.SplashProof
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Shoal
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pavement
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Yaw.Chip
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Witness

/-! Road tools: furnishing step operators for the chosen yaw. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Pillar Mirror

namespace Grant

variable {offers} (G : Grant Q paint offers)
include G

private lemma slotted : r.Slotted where
  pad := G.aboard.pad
  trim ha le := by
    rw [G.trim] at ha ⊢
    exact ha.mono (.of_forall le)
  steps h := by
    have t := h.terms
    rw [G.starts] at t
    exact t.mono fun _ h => h.2

/-- Yaw buttons (via slot restriction); mixable at rank one. -/
lemma tools [CouponKit.{1}] [BoardKit] {D : ℕ} {d : Bool} {y f}
    (yaw : Yaw Q d y f) {Y : Fin D → I → Tokens}
    (step : ∀ i, Steps r y (Y i)) :
    ∃ (x : ∀ i, Button M (Y i)),
      (∀ i, Q.Agent d (x i) (Q.color d ((wing r s d).here y)) f) ∧
        ∃ (E : Battery M) (o : ∀ i, StepOp (Y i) E), Plays r o x := by
  have sound := G.funded.sound d
  choose x h using fun i => Ministry.Floor.exists_agent (G.bank.basic.good d) sound
    yaw.white ((step i).onSlots G.slotted ⟨yaw.white.supports, yaw.white.nonneg⟩)
    yaw.live
  let mix (i : I) := Mixer.make (fun j => x j i)
  refine ⟨x, h, fun i => (mix i).C, fun j i => (mix i).send j, ?_⟩
  have ev : ∀ᶠ i in r.U.f, ∀ j, (M.bench i).rank (x j i).carrier = 1 :=
    eventually_all.mpr (fun j => ((h j).license sound).earns.rank)
  exact ev.mono (fun i hi => BoardKit.make_runs
    (M.bench i).sizeRank (M.bench i).rank_unit hi)

end Grant

/-! The earning raft. -/

open Cube

/-- Raft for advancement from n chips to n+1. Take cube from
chip index w = n+1-D. Only predecessors and top need be
sent to the pressure game. These see the same boosted battery
(boost chosen for prescribed marker mass c).
Landing uniformity is for the one requested picker. -/
theorem Grant.raft [WageKit] [CouponKit.{1}] [BoardKit] {offers}
    (R : Grant Q paint offers) : Raft Q paint := by
  intro d x y f j b yaw D n big ge m c pin hn T k
  obtain ⟨w, eq⟩ := Nat.exists_eq_add_of_le ge
  have chain : w + D = n + 1 := (add_comm ..).trans eq.symm
  have v := R.bank.basic.eagle
  have fund := yaw.fund v b
  have hp := (fund w).broad v R.hue
  obtain ⟨A, Y, p⟩ := pin.pool R.aboard.toAdjusted
    yaw.supports yaw.white.nonneg hp.white D
  obtain ⟨_, agent, E, o, play⟩ := R.tools yaw p.steps
  obtain ⟨G, h⟩ := rent M r m hn
  have sale : Sale r G m c := h
  have one := (show ∀ᶠ _ in r.U.f, _ from play).mono fun _ z => z.one
  let a (u : Vtx D) := rider G E (A u)
  have meet (u : Vtx D) (s : ℕ) (e : w + level u = s) :
      Speaking r (x + s • y) (a u) m c ∧ Precise r (x + s • y) (a u) := by
    rw [← e, add_smul, ← add_assoc]
    exact ⟨sale.speaking (p.ord u) one,
      (Approaches.const (p.ord u).white.supports).congr ((p.width u).mono fun _ => Eq.symm)⟩
  have high := meet ⊤ (n + 1) (by rw [top_level, chain])
  have swim := R.splashes T k b yaw big p play agent
  refine ⟨fun i => a (fore i), a ⊤, ?_, high.1, high.2, bridge L r G A o, ?_,
    swim.lands R.lamp_good sale chain⟩
  · intro i; exact meet _ _ (by have := below_level i; omega)
  · intro i
    have hi := (fund (n + 1)).valid
    rw [succ_nsmul] at hi ⊢
    exact R.paddle sale play (p.ord _) (p.ord _) (p.later (climax i)) (agent i) (fund n).valid hi

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
