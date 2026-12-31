module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Ignite.RunwayTranche
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.ClipTeeth
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Halo

/-!
# Ignition conclusion (Runway)

At the scout's nominal width, with the two yaws sufficiently
separated, ray clipping interlocks the XP horizontal wedge on the
scout's wide lamps with true VP vertical cuts there. This holds for
every admissible shooting on the stay, not just the short widths
used to establish stretch or tranche laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open scoped Ac
open Filter
open scoped _root_.Topology
open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Clip
open Emission Lander

namespace Ignite

private lemma lock_of_teeth {I : Type} {M : Machine I} {p : Lamps M} {s : PIT.Station I}
    {v k : ℚ → Bool → PIT.Plate p} {a ε : ℚ}
    (h : ∀ x A t, OrdMark s x A t → Teeth s x A t v k a ε) : Lock s v k a ε where
  interlock _ := {
    keep := fun ha _ _ u => (h _ _ _ u).keep ha
    enter := fun ha hb e _ _ u => (h _ _ _ u).enter ha hb e
    embed := fun ha hb e _ _ u => (h _ _ _ u).embed ha hb e
  }
  low hy := ⟨fun _ _ u => (h _ _ _ u).out hy, fun _ _ u => (h _ _ _ u).back hy⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
variable [Serre.Available.{0}]
variable [Custodian.PrintingKit] [Custodian.LooseKit]
variable {D : Daylight S} {c : Census} {v : Stay h.plate U y} {j : ℕ} {R : Province l}
  {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}

private theorem Stage.lock (f : Stage D c v j site r 3 a)
    (g : Scout v) {u : ∀ i, (g.q.lamps i).Shade ((g.q.run.years i).lamp)}
    {a' ε : ℚ} {b} (p : 0 < a') (lt : a' < a)
    (shade : ∀ᶠ i in U.f, (u i).Sound)
    (sails : Sails (f.period g 3) site.e b)
    (step : g.d ≤ ε * site.D) :
    Lock v.sta b (((h.narrow (fun _ => g.d) r).wide u).duo v.g a' v.r).cut a' ε := by
  let N := h.narrow (fun _ => g.d) r
  let k := ((N.wide u).duo v.g a' v.r).cut
  apply lock_of_teeth
  intro x A t mark
  let z := f.audit g (earlier mark)
  have high y (hy : XP.Live v.g a' x y) :
      ∀ᶠ i in U.f, k y false i (A i) = z.wall (v.award r) y g.d i := by
    have pay := f.salary.target (W := fun _ => g.d) g.booked.pos
      (.of_forall fun _ => le_rfl) (by decide : 3 ≤ 5) p lt.le
    have lift := (XP.Torches.wide_agrees N u (m := v.r) pay.flat shade).cuts y false
    filter_upwards [lift, pay.alike hy mark, shade] with i match_i eq snd
    exact (match_i (A i)).trans
      ((congrArg (u i).lift eq).trans (z.shade (n := v.lamps (fun _ => g.d)) _ y i snd).symm)
  have teeth := (f.ray g (earlier mark) lt.le).teeth (v := b) (k := k) sails high
    (fun _ _ => rfl) step
  exact ⟨teeth.keep, teeth.enter, teeth.embed, teeth.out, teeth.back⟩

variable [SprintKit] [PrintedKit] [Paycheck.PaycheckKit]

theorem industry (peel : XP.Peeling) (pr : Permit D c h) (po : Post D (c.emblem l) h) :
    Runway D (c.emblem l) h where
  tranche held := tranche held.wide held.stay peel pr po
  lock := by
    intro I U y q f₀ g₀ t j a R s₀ r ε u lit v booked held slots paid shade sails step
    obtain ⟨_, lt, f⟩ := stages pr po held.stay slots paid
    let g : Scout held.stay := ⟨q.W, q.e, q.flap, booked⟩
    exact f.lock g paid.1 lt shade sails step

end Ignite
end OAI.NumberTheory.Langlands.LatticeModifications.KH
