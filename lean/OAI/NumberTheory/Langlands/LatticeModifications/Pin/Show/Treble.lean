module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Vendor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Headroom
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Pool

import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# A row delivering radial tax

Row exists even for zero charge. Deliver along an interval near tip:
this is how to certify an *upper* bound as well as a lower bound on
the target price, by extrapolation.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin.Show
open Real Rates FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {x : Chip}

lemma treble [HaveKinematics] (A : Show q s t m u)
    (tr : D.choir.Trades D.tuner S.chassis m) (c : Cutter S.chassis x m)
    {k : Fin m.trunc} {r : S.chassis.Row m (leaf m k)} {tax}
    (h : A.RadialTax k r tax) :
    ∃ (e : Hall S D r) (fee : ℝ), dist 0 e ≤ u * m.lg^8 ∧
      ∀ a ∈ Set.Icc (nearTip m) 1, ∀ {y d exact},
        A.Test y d exact → D.ClearSong x (song s t (leaf m k) y) →
          Price exact (dull m u) (a * fee + tax d)
            (((voice D s t (leaf m k) y).row r).cash (interp 0 e a)) := by
  rcases h with rfl | ⟨i,ho,p,w,hw,tw⟩
  · have hu := A.hu
    exact ⟨0,0,by rw [dist_self]; positivity,fun a _ _ _ _ _ _ =>
      Price.eq _ (by unfold dull; positivity) (by simp)⟩
  have amp : m.M⁻¹ ≤ m.workerAmp := by growth unfold [Micro.workerAmp] [A.hm]
  obtain ⟨T,hT⟩ := A.ticket tr x r i ho (pool_slot p).1 (pool_slot p).2 rfl
    (pool_shift p) rfl rfl le_rfl amp (c.wt _ _).1
    ⟨hw.1,hw.2.trans (min_le_left ..)⟩
  let j := S.chassis.shift m (leaf m k) r
  let J := A.band i j w
  let b : Knob := ⟨J.cap,0,A.room i⟩
  have hb : J.Fits b := A.fits i j hw ⟨le_rfl,(A.room_pos i).le⟩ ⟨(A.room_pos i).le,le_rfl⟩
  refine ⟨T.probe b,T.base*J.cap, (T.short hb).trans ?_,?_⟩
  · change _ * J.cap ≤ _
    calc
      _ ≤ m.lg ^ 7 * (u*m.lg) :=
        mul_le_mul_of_nonneg_left (A.cap_le i (pool_shift p).1 w) (by positivity)
      _ = _ := by ring
  intro a ha y d exact hy hc
  have ha' : a ∈ Set.Icc 0 1 := ⟨(nearTip_mem m).1.le.trans ha.1,ha.2⟩
  have ok := (hT hy hc).interp_price A.hm A.hu T.op.fits_zero hb ha'
  have e : J.bill T.base (d i) (blend 0 b a) = a * (T.base*J.cap) + tax d := by
    have le : d i ≤ a * A.room i := (A.le_nearTip_room i hy.mem).trans
      (mul_le_mul_of_nonneg_right ha.1 (A.room_pos i).le)
    rw [tw]
    change T.base * ((1-a)*0+a*J.cap) + J.width *
      min ((1-a)*0+a*0+d i) ((1-a)*0+a*A.room i) = _ + J.width * d i
    simp only [mul_zero,zero_add,min_eq_left le]
    ring
  rw [← e]
  rw [T.zero] at ok
  exact ok

end OAI.NumberTheory.Langlands.LatticeModifications.Pin.Show
