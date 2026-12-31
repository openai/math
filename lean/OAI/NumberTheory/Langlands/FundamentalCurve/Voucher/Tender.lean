module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.RollSwap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Hops
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SocketTurn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post.PostMover

/-! # Coach with spectator -/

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

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}
variable {M N : I → R.N} {M' N' : T.Bundle}
variable (e : Bridge a (fun i => R.ofN (M i)) M') (e' : Bridge a (fun i => R.ofN (N i)) N')
variable [DeviationAPI]

def Coach.withWire (X : d.Coach) (e : Bridge a (fun i => R.ofN (M i)) M') : d.Coach where
  body := Post.withWire (wc m) X.body M
  core := X.core.tensor M'
  base := (X.base.tensor e).socket
    (fun i => (m.twistMover false d.v (d.c i)).app _ _)
    (.of_forall fun _ => (m.coh_twistMover ..).iso ..)
  slot w f := (X.slot w f).tensor M'
  pay w _ hf := ((X.pay w hf).tensor e).socket
    (fun i => (m.slotMover false l _ _).app _ _)
    (.of_forall fun _ => (k.facts (hf.all_width _)).mover.iso ..)
  q i := (X.q i).companion (M i)
  err w := by
    have t := e.tendsto_rank.mul (X.err w)
    rw [mul_zero] at t
    exact squeeze_zero (fun i => Cert.err_nonneg ..) (fun i => (X.q i).companion_err _ _) t

def On.withWire (x : On X w) (e : Bridge a (fun i => R.ofN (M i)) M') :
    On (X.withWire e) w where
  tape := x.tape.tensor M'
  bridge := (x.bridge.tensor e).socket (fun i => (X.q i).bookSwap (M i) _)
    ((d.wide w).mono fun i hi => (X.q i).bookSwap_iso _ hi)

lemma On.withWire_ev (x : On X w) (hf : l.SlotOK 0 f) :
    (x.withWire e).ev hf = x.ev hf ▷ₐ M'.obj := by
  have g := x.bridge.mor_tMap e (X.pay w hf) e (fun i => (X.q i).ev _ _) (fun _ => aid _)
  rw [Bridge.mor_aid] at g
  refine Eq.trans ?_ g
  apply Bridge.socket_change
  exact (d.wide w).mono fun i hi => (X.q i).companion_ev _ hi (hf.all_width _)

lemma Coach.withWire_rad (X : d.Coach) (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    (X.withWire e).rad p u w hf = X.rad p u w hf ▷ₐ M'.obj := by
  have g := (X.pay u hf).mor_tMap e (X.pay w hf) e
    (fun i => (X.q i).rad p _ _ _) (fun _ => aid _)
  rw [Bridge.mor_aid] at g
  refine Eq.trans ?_ g
  apply Bridge.socket_change
  exact .of_forall fun i => (X.q i).companion_rad _ (hf.all_width _) hp (by gcongr)

lemma On.Lit.withWire {x : On X w} (h : x.Lit) : (x.withWire e).Lit := by
  obtain ⟨f,hf,m⟩ := h
  refine ⟨f,hf,?_⟩
  rw [withWire_ev]
  exact (T.exact_right M'.obj).map_monic m

lemma Lift.withWire_slot [RelAPI] (h : Lift (X.withWire e) (Y.withWire e'))
    (w) (hf : l.SlotOK 0 f) :
    ((X.pay w hf).tensor e).Lifts ((Y.pay w hf).tensor e')
      (Post.rotate (fun i => m.slotMover false l (w + d.c i) f) h.rel)
      (h.slot w f) :=
  Bridge.socket_turn _ _ _ _ (h.slot_lifts w hf)

end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
