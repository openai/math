module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Radiance
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stop
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Get
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Star
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Earn
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Comparing ranges in a booth

Consider vertical payments from two brackets to the same bracket
along the same tape. We can compare the ranges at delta if we can
compare the two payments on wire, i.e. have inclusion of the two
source cabin tops. (One thinks of a smaller vanishing cost as buying
a larger portion of this common object.)
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust

open scoped Ac
open PIT LongBridge

section
variable {I : Type} [Serre.Available.{0}] {B : Machine I} {p : Lamps B}
    {U : UFrame I} {d : WheelDial U p} {A : Type}

section
variable {a b : Batch B.N} {x y : Chest A d a} {z : Chest A d b} {f : Tape B a b}

/-- Range comparison for base payments. -/
lemma cash_le (lx : x.Live) (ly : y.Live) (lz : z.Live)
    (ex : x.Earns z f) (ey : y.Earns z f) (h : x.cabin.top ≤ y.cabin.top) :
    (x.map z f).range ≤ (y.map z f).range := by
  apply (light_sat U (bulbs p)).faithful.sub_le_sub.mp
  rw [(light_sat U (bulbs p)).exact.sub_range, (light_sat U (bulbs p)).exact.sub_range]
  have hi : lx.good.sq.hi ≤ ly.good.sq.hi := by
    rw [lx.good.sq_hi, ly.good.sq_hi]
    exact lx.stable.high.ge.trans (h.trans ly.stable.high.le)
  -- Any cash-source input s marking t lifts to a wire element r.
  -- That same r marks a cash-source input for y by hi.
  -- Both earned squares take r by the same wire map; hence t agrees.
  intro t ht
  obtain ⟨s, rfl⟩ := Mor.mem_range.mp ht
  obtain ⟨r, hx⟩ := lx.good.sq.exists_has s
  obtain ⟨s', hy⟩ := ly.good.sq.mem_hi.mp (hi (lx.good.sq.mem_hi.mpr ⟨_, hx⟩))
  exact Mor.mem_range.mpr ⟨s', lz.good.sq.uniq (Chest.earned_square ly lz ey hy)
    (Chest.earned_square lx lz ex hx)⟩

end

open Peak Rees Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {r : Roster} {S : Wall.Shape r} {x y : Pod S B} {v : Arena S B}
    {q : Duo x y v} {P : High v} {C : Rees.Crown v} {h : ℚ}
    {H : Heart} {b : Bourse x y H A}

/-- Delta images are monotone in base images. (No booth hypotheses here.) -/
lemma delta_le (ok : b.Valid q P C) (j : Window h)
    {s s' t : Bracket x y} {f : Lots s t} {f' : Lots s' t}
    (os : s.Open q h) (os' : s'.Open q h) (ot : t.Open q h)
    (e : b.Earns q P h s t f) (e' : b.Earns q P h s' t f')
    (base : (b.base.map f).range ≤ (b.base.map f').range) :
    ((b.delta j).map f).range ≤ ((b.delta j).map f').range := by
  rw [← Sb.ker_proj ((b.delta j).map f').range]
  apply Mor.range_le_ker_iff.mpr
  apply ok.joint j ⟨_, os⟩
  intro k
  have eq : b.base.map f ≫ₐ b.beta j k t = b.beta j k s ≫ₐ (b.delta j).map f :=
    ok.natural j k (a := ⟨_, os⟩) (d := ⟨_, ot⟩) ⟨_, e⟩
  have eq' : b.base.map f' ≫ₐ b.beta j k t = b.beta j k s' ≫ₐ (b.delta j).map f' :=
    ok.natural j k (a := ⟨_, os'⟩) (d := ⟨_, ot⟩) ⟨_, e'⟩
  rw [Mor.seq_zero, ← Mor.seq_assoc, ← eq, ← Mor.range_le_ker_iff, Sb.ker_proj]
  refine le_trans (b := (b.base.map f' ≫ₐ b.beta j k t).range) ?_ ?_
  · rw [Mor.range_seq, Mor.range_seq]
    exact (b.beta j k t).push_mono base
  · rw [eq']
    exact Mor.range_seq_le _ _

end

open Sleeve Lighthouse Peak Rees Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open Clerk Custodian

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
    {Ω : Worth.Mask S} {e : Eagle s Ω}
    {R : Roster} {D : Wall.Shape R}
    {I : Type} {B : Machine I} {L : Lamps B} {h : Holders L}
    {x y : Pod D B} {v : Arena D B}

/-- Physical toll at a pose. -/
def burn (i : Sail e x) (k : Sail e y) (b : Bool) : (Seat.arm x y b).P.Yaw → s.Pair → ℝ :=
  match b with
  | false => fun z => e.toll i.d (i.fee z)
  | true => fun z => e.toll k.d (k.fee z)

variable {r : PIT.Station I}

private lemma small {Q : Ministry.Floor r h e} (ok : Q.Basic)
    {f : e.P.O.Fee} (hf : e.P.O.Valid f) (b : Bool) :
    SmallFee (e.toll b f) := by
  have g := ok.good b
  obtain ⟨c, -, hc⟩ := g.sound.bounded hf.mem
  refine ⟨fun _ => hf.nonneg g.debit _, max 0 c, le_max_left .., ?_⟩
  exact fun _ => (hc _).trans (le_max_right ..)

variable [Serre.Available.{0}]

section
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}
    {i : Sail e x} {k : Sail e y} {A : Batch B.N} {t : Qty}

/-- Use the active wing's formula for the chest of a pose. -/
lemma on_pose (ok : Q.Basic) {c j : ℚ} {b : Bool}
    {ray : ℚ →+ (Seat.arm x y b).P.Yaw} {u : ℚ}
    (row : FundedRow Q paint i k c ((steppe x y b ray t u).bracket A) j) :
    Audience r (sector x.F t + sector y.F t) A ∧
      SmallFee (burn i k b (ray u)) ∧
      ((booth Q i k).chest ((steppe x y b ray t u).bracket A)) =
        coffer r (dial Q) Q.screen Ω (burn i k b (ray u)) (sector x.F t + sector y.F t) A := by
  rw [steppe_eq] at *
  cases b
  · exact ⟨row.audience, small ok row.left.yaw.live.valid i.d, booth_left _ _ _ rfl⟩
  · exact ⟨row.audience, small ok row.right.yaw.live.valid k.d, booth_right _ _ _ rfl⟩

variable [PrintingKit]

/-- For two physical prices the same voice can be picked; film monotonicity. -/
lemma top_le (bank : Clerk.Bank Q paint) (aud : Audience r t A)
    {u v : s.Pair → ℝ} (hu : SmallFee u) (hv : SmallFee v) (h : v ≤ u) :
    (coffer r (dial Q) Q.screen Ω u t A).cabin.top ≤
      (coffer r (dial Q) Q.screen Ω v t A).cabin.top := by
  obtain ⟨⟨m, c, speaks⟩, -⟩ := bank.wind.swap.picked aud
  exact (pick r L t A).icon.push_mono
    ((dial Q).get_mono ((bank.famous speaks).anti hv hu h))

end

variable [PrintingKit]
    {Q : Ministry.Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
    {i : Sail e x} {k : Sail e y} {q : Duo x y v} {P : v.Envelope L}

/-- On one wing compare streaks directly through vertical costs. -/
theorem streak_le (bank : Clerk.Bank Q paint) (rad : Radiance Q paint i k q P)
    {j : ℚ} (pos : 0 < j) {t : Qty} {b : Bool}
    {ray ray' : ℚ →+ (Seat.arm x y b).P.Yaw}
    {d z z' pay pay'}
    (stop : Stop (bourse Q i k) q (lease P) j d b ray t z pay)
    (stop' : Stop (bourse Q i k) q (lease P) j d b ray' t z' pay')
    {u u'} (room : Room d z u) (room' : Room d z' u')
    (le : burn i k b (ray' u') ≤ burn i k b (ray u)) :
    Glides (bourse Q i k) v.wharf.st j (steppe x y b ray t u) (steppe x y b ray' t u') t := by
  intro A m E c slot
  have jwin : j ∈ Set.Ioc 0 j := ⟨pos, le_rfl⟩
  have op := (stop.rod slot).opened room
  have op' := (stop'.rod slot).opened room'
  have base := (stop.rod slot).opened (u := 0) ⟨le_rfl, room.1.trans room.2⟩
  have e := (stop.rod slot).down room le_rfl room.1
  have e' := (stop'.rod slot).down room' le_rfl room'.1
  -- Via open brackets and earned vertical arrows it suffices
  -- to compare the cabin tops. delta_le uses bin naturality.
  apply delta_le rad.valid ⟨_, jwin⟩ op op' base e e'
  apply cash_le (rad.ready op j jwin).toLive (rad.ready op' j jwin).toLive
    (rad.ready base j jwin).toLive e.base e'.base
  obtain ⟨aud, small, eqChest⟩ := on_pose bank.basic (rad.row op j jwin)
  obtain ⟨-, small', eqChest'⟩ := on_pose bank.basic (rad.row op' j jwin)
  rw [eqChest, eqChest']
  exact top_le bank aud small small' le

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust
