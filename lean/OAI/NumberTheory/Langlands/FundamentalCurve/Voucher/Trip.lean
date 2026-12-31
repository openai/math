module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Arrival
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Ticket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpEpi
import OAI.NumberTheory.Langlands.FundamentalCurve.AmbientConstruction
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # The short exact trip -/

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

namespace Depot
open Filter Topology
variable {I : Type} {U : UFrame I}
variable {k : Kit l m}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
variable {d : Depot a k} {r : Ballot a F l m l' m'}
variable {A B : I → m.H.Bundle} {C D : T.Bundle}
variable {b : Bridge a (Post.bundles d.ground A) C}
variable {c : Bridge a (Post.bundles d.ground B) D}
variable (x : d.Ticket r b) (y : d.Ticket r c)
variable {E : I → m.H.Bundle} {C' : T.Bundle}
variable {bc : Bridge a (Post.bundles d.ground E) C'}
variable (z : d.Ticket r bc)
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}
variable [SetupPricesAPI] [RatesAPI]
variable [EvalMPAPI]

lemma Ticket.ok (w) (hf : l.SlotOK 0 f) : x.flag.label.SlotOK w f := by
  rw [(x.valid.fair_rates r.fair).slotOK, ← r.fair_rates.slotOK]
  exact hf.all_width w

lemma Ticket.sharp (hp : p ∈ t'.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    (Q.place p).Sharp (x.coach.rad p u w hf) := by
  rw [x.rad_eq (r.uses.symm ▸ hp) le hf]
  exact (x.valid.fair r.fair).prices.slots.valid.sharp
    (x.valid.uses.symm ▸ hp) (x.ok _ hf) (by gcongr)

structure Trip where
  start : Lift x.coach (y.coach.pair y.coach)
  finish : Lift (y.coach.pair y.coach) z.coach
  short : ShortExactA start.core finish.core
  delta : x.flag.shift + z.flag.shift = y.flag.shift + y.flag.shift

namespace Trip

variable {x y z}
variable (j : Trip x y z)
variable [RelAPI]

omit [EvalMPAPI] [RatesAPI] in
lemma tape (wx : 0 < w + x.flag.shift) (wz : 0 < w + z.flag.shift)
    {i p}
    (hi : j.start.Plays (x.onTape w) ((y.onTape w).pair (y.onTape w)) i)
    (hp : j.finish.Plays ((y.onTape w).pair (y.onTape w)) (z.onTape w) p) :
    ShortExactA i p := by
  let := r.ambient
  refine hi.arrive hp (x.lit w) (z.lit w) j.short ((T.rank_bip ..).trans ?_)
  have wy : 0 ≤ w + y.flag.shift := by linarith [j.delta]
  change (y.flag.T w).rank + (y.flag.T w).rank = (x.flag.T w).rank + (z.flag.T w).rank
  rw [x.rank,y.rank,z.rank,max_eq_left wx.le,max_eq_left wy,max_eq_left wz.le]
  linarith [j.delta]

private lemma high (hf : l.SlotOK 0 f) :
    ∀ᶠ w in atTop, (j.finish.slot w f).Epic := by
  filter_upwards [eventually_gt_atTop (-x.flag.shift),
    eventually_gt_atTop (f.mass - z.flag.shift)] with w xx zz
  have lit : ((y.onTape w).pair (y.onTape w)).Lit := by
    obtain ⟨g,hg,m⟩ := y.lit w
    exact ⟨g,hg,by rw [On.pair_ev]; exact bip.monic_map m m⟩
  obtain ⟨i,hi⟩ := j.start.exists_plays (x.onTape w) _ lit
  obtain ⟨p,hp⟩ := j.finish.exists_plays ((y.onTape w).pair (y.onTape w)) _ (z.lit w)
  have exact := j.tape (by linarith) (by linarith [f.mass_nonneg]) hi hp
  apply Mor.Epic.of_seq (f := ((y.onTape w).pair (y.onTape w)).ev hf)
  rw [Lift.Plays.eq hp hf,z.eval]
  exact exact.epic.seq ((z.valid.fair r.fair).prices.slots.valid.eval_epic
    (z.ok _ hf) (by linarith))

private lemma epic (u) (hf : l.SlotOK 0 f) : (j.finish.slot u f).Epic := by
  obtain ⟨w,epi,le⟩ := ((j.high hf).and (eventually_ge_atTop u)).exists
  have sharp (p) (hp : p ∈ t'.uses) :
      (Q.place p).Sharp (j.finish.slot u f).range.incl := by
    have hp' : p ∈ t.uses := r.uses.symm ▸ hp
    refine Place.lower_sharp ?_ (z.sharp hp le hf) epi (j.finish.rad hp' le hf)
    rw [Coach.pair_rad _ _ hp' le]
    exact (y.sharp hp le hf).double
  have inf : t'.uses.Infinite := r.fair.prices.slots.valid.infinite
  obtain ⟨p,hp,q,hq,ne⟩ := inf.nontrivial
  have iso := (sharp p hp).isIso (sharp q hq) (r.right.tape.places.coprime hp hq ne)
  rw [← Mor.factor_incl (j.finish.slot u f)]
  exact (Mor.factor_epic _).seq iso.epic

lemma slot (w) (hf : l.SlotOK 0 f) :
    ShortExactA (j.start.slot w f) (j.finish.slot w f) := by
  have hf' : l'.SlotOK 0 f := r.fair_rates.slotOK ▸ hf
  obtain ⟨rx,dx⟩ := x.valid.fair_slot r.fair (hf'.all_width (w + x.flag.shift))
  obtain ⟨ry,dy⟩ := y.valid.fair_slot r.fair (hf'.all_width (w + y.flag.shift))
  obtain ⟨rz,dz⟩ := z.valid.fair_slot r.fair (hf'.all_width (w + z.flag.shift))
  refine short_of_euler (j.start.monic j.short.monic w hf) ?_ (j.epic w hf) ?_ ?_
  · rw [← Lift.slot_seq _ _ _ hf]
    exact Lift.slot_eq_zero j.short.exact.seq_eq_zero w hf
  · rw [← Bundle.rank_eq_rk,← Bundle.rank_eq_rk,← Bundle.rank_eq_rk]
    exact (T.rank_bip ..).trans (congrArg₂ (· + ·) (ry.trans rx.symm) (ry.trans rz.symm))
  · refine (T.deg_bip ..).trans ?_
    change (y.flag.slot w f).deg + (y.flag.slot w f).deg =
      (x.flag.slot w f).deg + (z.flag.slot w f).deg
    rw [dy,dx,dz]
    linear_combination -f.moment * j.delta

end Trip
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
