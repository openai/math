module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Ducat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Halo
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust.Rebook
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust.Taller
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Financing capacity on the sum of two yaw payments

For this one capacity request we issue the series with rebooking
(Rebook.lean). In a late round we can run this second pair of poses as
well and their crossing. We cover both second-bump streaks of the
original posting: use Taller on each side to compare with rebooked
payments, which have no higher vanishing charges. The covering streak
is a first-bump one, so was budgeted on one (trimmed) side only.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust

open Wall Supply PIT Mandate Filter Sleeve Lighthouse Custodian
open scoped Flume

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {H : Head P} {I : Type} {M : Machine I}
  {r : Cab M P} {a : Staff M} {c : Census}

section

variable {q : Policy H} {m : Bool → S.FanMap}
    (sub : ∀ b, (m b).Sub (q.mark b))
    {Ω : Worth.Mask S} {z : Rebook H}
    {o : Round z.fst.spindle Ω}

/-- Same round; in particular definitionally the same Jubilee. -/
abbrev also (o : Round z.fst.spindle Ω) : Round z.snd.spindle Ω := { o with }

variable [HaveLocale] [Serre.Available.{0}] [PrintingKit]
    (s : z.fst.Posted q r.W) (s' : z.snd.Posted (trim q m) r.W)
    (w : o.j.Wages r c a)

include sub s s' w

variable {b : Bool} {x : Qty} {u v : ℚ}

/-- Original second-bump streak covered by *any* bump in that rebooked slot's Room. -/
lemma same (stop : Stops q o r a b x u) (rebooked : Stops (trim q m) (also o) r a b x u)
    (room : Sleeve.Room z.fst.d u v) :
    Glides (press r a o.j).B (o.j.arena r a.z).wharf.st q.j
      ((o.yaw r a).seat b x (u + 2 * z.fst.d)) (((also o).yaw r a).seat b x v) x := by
  refine streak_le w.powder.receives.bank w.radiance s.shelf.pos stop rebooked
    ⟨room.1.trans room.2, le_rfl⟩ room ?_
  intro t
  have h := bill_le sub s s' b room.1 room.2 t
  cases b <;> exact h

lemma both (halo : Halo)
    (stop : Stops q o r a b x u) (rebooked : Stops (trim q m) (also o) r a b x u)
    (stop₂ : Stops q o r a (!b) x v) (rebooked₂ : Stops (trim q m) (also o) r a (!b) x v)
    (pass : (trim q m).passage b u v Ω)
    {ε : ℝ} (he : 0 < ε) :
    PairCap (press r a o.j).B (r.station P.F) q.j (o.yaw r a) (fun _ => z.fst.d)
      b x u v ((trim q m).invoice (!b) x v Ω) ε := by
  intro A i E k slot
  have kn : 0 ≤ k := ge_of_tendsto slot.tends <| .of_forall fun _ =>
    mul_nonneg (Bench.rank_nonneg ..) (Scale.unit_pos ..).le
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg he.le kn))
  have rep := slot.repad (p := 2) (by norm_num) r.wheel.starts
  have top : Sleeve.Room z.fst.d u (u + 2 * z.fst.d) :=
    ⟨add_nonneg stop.nn (mul_nonneg (by norm_num) s.run.le), le_rfl⟩
  have mid : Sleeve.Room z.fst.d v (v + z.fst.d) :=
    ⟨add_nonneg stop₂.nn s.run.le, by linarith [s.run]⟩
  -- Both second bumps covered by the rebooked first bump.
  have cr := halo (o := also o) s' w pass rebooked rebooked₂ slot
  have one := same sub s s' w stop rebooked top rep
  have two := same sub s s' w stop₂ rebooked₂ mid rep
  refine le_trans ((len _).sb_mono (sup_le (one.trans cr) two)) ?_
  -- Its own length furnished on the second posting.
  rw [mul_comm]
  have hi := (rebooked₂.rod rep).knit.high mid le_rfl
    (show 0 ≤ v + z.fst.d - z.fst.d by rw [add_sub_cancel_right]; exact stop₂.nn)
  rw [add_sub_cancel_right] at hi
  exact hi

end

/-- Given passage after trimming, caps can be purchased at the *trimmed* rate. -/
lemma cap [HaveLocale] [Serre.Available.{0}] [PrintingKit] [Flume]
    (halo : Halo) {q : Policy H} {J : UFrame ℕ} {g : Sovereign}
    (s : q.Signed) (glow : q.Aglow) (tail : J.f ≤ atTop)
    (act : ∀ j : Jubilee P, j.H = H → j.Valid c g →
      j.Wages r c a ∧ Ribbon.Fiat.Activated j r a)
    {m : Bool → S.FanMap} (sub : ∀ b, (m b).Sub (q.mark b))
    {Ω : Worth.Mask S} {b x u v}
    (hu : q.letAt b x u) (hv : q.letAt (!b) x v)
    (pass : (trim q m).passage b u v Ω) :
    ∃ e, Series e q r.W ∧
      (q.boost e).Capped J c g q.j (press r a) Ω b x u v ((trim q m).invoice (!b) x v Ω) := by
  obtain ⟨z, h, h'⟩ := rebook s (sign sub s) r.W
  refine ⟨_, h, fun ε he => ?_⟩
  filter_upwards [(h'.funded hu).filter_mono tail, (h'.funded hv).filter_mono tail]
    with i fu fv
  intro o chosen val stop stop'
  obtain ⟨w, rib⟩ := act o.j rfl val
  have post := h'.posted i
  have paid := post.paid (o := also (z := z i) o) glow rib
  intro A marker E k slot
  exact both sub (h.posted i) post w halo
    stop (post.stops hu fu chosen paid) stop' (post.stops hv fv chosen paid) pass he slot

/-- Capacity by rebooking and reusing the passage criterion on the second posting. -/
public theorem ducat_of [PrintingKit] (halo : Halo) : Ducat := by
  intro K _ _ S p l y P I M _ _ _ H q r a J c g s glow tail act Ω b x u v δ hu hv ok
  obtain ⟨-, -, w, hw, ⟨θ, pos, le, vel, gap⟩, slide, rfl⟩ := ok
  constructor
  · intro thin
    have z : area Ω = 0 :=
      le_antisymm ((area_self Ω).ge.trans (not_lt.mp thin)) MeasureTheory.measureReal_nonneg
    exact (mul_eq_zero_of_left z _).ge
  · let m := fun i => if i = b then q.mark b else w
    have orig : m b = q.mark b := ite_eq_left rfl
    have replaced : m (!b) = w := ite_eq_right (by cases b <;> decide)
    have sub : ∀ i, (m i).Sub (q.mark i) := by
      intro i
      rcases show i = b ∨ i = (!b) by cases b <;> cases i <;> decide with h|h
      · rw [h, orig]
        exact Set.Subset.rfl
      · rw [h, replaced]
        exact hw
    have pass : (trim q m).passage b u v Ω := by
      refine ⟨⟨θ, pos, le, vel, gap.le⟩, fun d hd => ?_⟩
      change (m (!b)).Slides (m b) _
      rw [orig, replaced]
      exact slide d hd
    intro _
    rw [← replaced]
    exact cap halo s glow tail act sub hu hv pass

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust
