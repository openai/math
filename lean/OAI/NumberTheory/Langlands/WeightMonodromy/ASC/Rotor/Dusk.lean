module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Fuel
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Ticket
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Roll
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Encoding
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCost.Cost
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Snowy
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Invariance

/-! Low price bound via the normalized winding cost. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding
open scoped ENNReal

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  (d : Drum R K) (h : M.Valid)

/-- Height of the normalized coil. -/
def crest {A : Alphabet} (x : K.G → S.Flag A) (κ z : ℝ) : ℝ≥0∞ :=
  (d.shell M A).height (wind d.bundle (M.r.tile A) d.slot d.I Set.univ
    (fun g => send h (x g)) d.w κ z)

theorem raw_roll {A : Alphabet} (x : K.G → S.Flag A) {κ : ℝ} (hk : 0 < κ) (z : ℝ) :
    d.raw h (fun g => (roll d.ok hk z).run (x g)) ≤ d.crest h x κ z := by
  rw [raw, eq_iSup, strands_run]
  have e : (roll d.ok hk z).age = fun t => d.w * sel κ z t := rise_eq _ _ _
  rw [e, crest, wind]
  simp_rw [Set.mem_univ, iSup_true]
  rw [Bundle.height, EReal.coe_toENNReal_eq_max]
  exact le_max_right _ _

variable {I : Type} [Finite I] {r : Recipe K.G I}
    {C : Climate S} {d h}

theorem raw_signal (hc : Breeze C) (stable : d.Stable h)
    {κ : ℝ} (hk : 0 < κ) (z : ℝ) :
    d.raw h (fun g => (roll d.ok hk z).run (signal r C g)) ≤ d.crest h (signal' r C) κ z := by
  simp_rw [← hc.pad, Motion.run_port]
  rw [stable _ _ (fun _ => Motion.ages _ _)]
  exact d.raw_roll h _ hk z

variable {J : d.Fee M r.Hot} {t : Fork M.r r.stock} {c τ B : ℝ}

theorem dusk (hc : Breeze C) (hf : r.Frame C B) (card : 1 < Nat.card r.Hot)
    (stable : d.Stable h) (qu : d.Quiet h r C J)
    (price : d.Adjust h r C J t τ)
    (fuel : d.Fuel h r C c)
    (hc₀ : 0 < c) (hb : 1 ≤ B) (ht : 0 < τ)
    {κ : ℝ} (hk : 0 < κ) (hl : κ ≤ 1) :
    Reserve (d.bay.night d.b) (snow d.b c B τ κ)
      (fun z => d.bay.price t.core (fun g u => M.trait (((r.palette C).k g).ge u))
        (rise d.b κ z)) := by
  have pos : 0 < amplitude r := zero_lt_one.trans_le (amp_one hf)
  have kp := div_pos hk pos
  have integral := (fuel _ kp).winding
  rw [mul_one] at integral
  rw [night_eq]
  refine reserve_drift d.ok ((S.rk_top _).trans S.rank_eq)
    hc₀ hb ht hk hl (amp_one hf) (amp_le hf hb)
    d.I.len_pos d.len.le (h := d.crest h (signal' r C) (κ / amplitude r))
    (signal r C) (tone r C) (hc.signal_sq card) (hc.tone_sq card) hc.tone_mean
    integral ?_

  intro z
  let m := roll d.ok hk (amplitude r * z)
  let x := fun g => m.run ((r.palette C).k g)
  have eq : d.link h x =
      d.bay.coil t.core (fun g u => M.trait (((r.palette C).k g).ge u))
        (rise d.b κ (amplitude r * z)) :=
    d.link_run h m _
  rw [Bay.price, ← eq]
  refine (price.core_le (x := x) (fun _ => m.ages _)).trans (add_le_add ?_ ?_)
  · have e : x = fun g => (roll d.ok kp z).run (signal r C g) := by
      funext g
      exact (congrArg m.run (hc.signal_scale card hf.theta_pos g)).symm.trans
        (roll_scale d.ok hk pos z _)
    rw [e]
    exact raw_signal hc stable kp z
  · rw [EReal.coe_le_coe_iff, ← draft_roll d.ok hk _ _ _ ht.le pos]
    refine (sub_le_self _ (qu.low m)).trans_eq ?_
    simp_rw [hc.signal_scale card hf.theta_pos, hc.tone_scale card hf.theta_pos ht.le]
    rfl

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! From winding cost to fuel. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding Lab

namespace Drum

open ArithmeticGeometry.Langlands

theorem universal (K : GField) : Coset ⊥ K Set.univ := by
  refine ⟨bot_le, 1, ?_⟩
  have card : Nat.card (⊥ : GField).G = 1 := GField.card_G _ |>.trans LField.d_bot
  let : Subsingleton (⊥ : GField).G := (Nat.card_eq_one_iff_unique.mp card).1
  ext x
  exact iff_of_true trivial (Subsingleton.elim _ _)

private theorem ratio (Y : ALab finiteKit) (h : 1 < Nat.card Y) :
    Real.log (Nat.card (Y.prod Y)) / Real.log (Nat.card Y) = 2 := by
  have hp : 0 < Real.log (Nat.card Y) := log_pos (A := Y.lab) h
  change Real.log (Nat.card (Y × Y)) / _ = 2
  rw [Nat.card_prod, ← sq, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ hp.ne']
  norm_num

variable {B : Base} [Ambient B.R] {K : GField} {S : Static} {M : Mount S B.R}
  {d : Drum B.R K} {h : M.Valid} {C : Climate S}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {n : ℕ} {I : Type} {r : Recipe K.G I}

theorem fuel {c : ℝ} (cost : WindCost B (pattern h C) ρ ⊥ c)
    (good : GoodWire B K d.toEpochWire d.w) (enc : Encoding ρ n K r) :
    d.Fuel h r C c := by
  intro κ pos
  have kill (x : (hub r).prod (hub r)) : ℓ^n • x = 0 := by
    exact Prod.ext (enc.kill x.1) (enc.kill x.2)
  have hc := cost.bound n enc.n_pos good (universal K) _ _ _ kill enc.kill enc.card enc.low
    d.I (d.I.len_le.trans (by norm_num)) d.pos d.slab_mass pos
  rw [d.slots.rank, one_mul, div_self d.pos.ne', ratio _ enc.card] at hc
  exact hc

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Cold-static overlay for low windings. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
variable {S : Static} {G I : Type} [Finite I] {C : Climate S} {r : Recipe G I} {B : ℝ}

theorem Breeze.overlay (hc : Breeze C) (hf : r.Frame C B) :
    Overlay (r.palette C) B where
  add g := by
    rw [r.palette_x_eq hc.toValid hf.theta_pos.le]
    rw [add_comm (r.palette C).cold]
  k g := by
    change (C.tag (r.rod g) r.theta).pair _ ≤ _
    rw [hc.tag_sq, ← amp_sq]
    nlinarith [amp_limit hf]
  shift := by
    let x := C.tag r.pin r.theta
    let y := C.thermal r.stock.core (-r.theta)
    change (x.toScore + y.toScore).pair (x.toScore + y.toScore) ≤ _
    have hx : x.pair x ≤ B^2 := by
      rw [hc.tag_sq, ← amp_sq]
      exact amp_limit hf
    have hy : y.pair y ≤ B^2 := by
      unfold y
      rw [← C.tag_refl, hc.tag_sq, neg_sq]
      exact hf.core
    rw [Score.add_pair_self x.l2 y.l2]
    nlinarith [Score.d2_sq x.l2 y.l2]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
