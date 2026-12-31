module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Balcony

/-!
# The high side

From a tuned score:

* supplementary-road recital supplies simultaneous steps;
* this gets low loss at all high primary-road points;
* this control gives a test family witnessing Votive;
* hence the fare settlement.

The score is the same throughout; in particular, we do not
need any compatibility of receipts or arrows along the axis
relating the two roads.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

open _root_.CategoryTheory DG

variable {σ : Type} {d : Road x σ}

section Fan

open Probe (axis bundle)

private theorem white_later {F : Face} {a b : Qty} (h : F.White a)
    (le : a ≤ b) (s : F.supports b) : F.White b := by
  refine ⟨s,h.nonneg.trans le,fun r hr => ?_⟩
  obtain ⟨i,hi⟩ := h.positive r hr
  exact ⟨i,hi.trans_le (le _)⟩

variable (u : Ushers o)
include u

variable {d : Road x (Option x.F)}

private theorem valid_fan (front : FrontRow)
    (f : ∀ t, (d.f.obj t).val.tag.width = fan x t.level) :
    (seating (d.opened w)).Valid := by
  refine ⟨u.wide d, probeHigh _, front _ _, fun s => ?_⟩
  change ∀ᶠ p in atTop, d.opened w s (bundle _ p)
  have pos := o.ready.fits.saddle.pos_x
  obtain ⟨k, hk⟩ := (Last.top_open s f (u.support s) pos 0).exists
  let b : Option x.F → ℚ := 0 + axis (none : Option x.F) k
  filter_upwards [eventually_ge_atTop b] with p le
  apply white_later hk
  · change 0 + s.grain.width + _ ≤ 0 + s.grain.width + _
    rw [f,f]
    gcongr
    intro i
    by_cases h : i ∈ x.F
    · simp only [fan, Face.extend_apply, dite_eq_left h]
      exact add_le_add (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun j _ => le j))
        (pos _).le) (le _)
    · simp [fan,Face.extend_apply,h]
  · intro i h
    change (0 + s.grain.width + _) i = _
    rw [f]
    simp [fan,Face.extend_apply,h,u.support s i h]

end Fan

variable [Serre.Available.{0}] [RoofLaw]
  [MintLaw] [Probe.PricingAPI] [Probe.ComparisonAPI]
  {A : Mint o.hearer.heart} {N : Mint o.P.reader.heart}
  {G : Enh (cpx w.Seed) (o.Test.Rep N.metal.C)}
  {H : Heart} {c : Band o H}

variable (front : FrontRow) (u : Ushers o)
  (tune : Tuned c) (back : Balcony o G)
  (a : A.Good 1) (n : N.Good 1)

include front u tune back a n

private theorem stairs {d : Road x (Option x.F)} (g : d.Good)
    (f : ∀ p, (d.f.obj p).val.tag.width = fan x p.level)
    {X} (r : Receipt w d o.hearer A X) (e : w.Seed) :
    Last.Steps (c.score (crowd o)) e g := by
  choose F rail using fun t => u.rail t g
  obtain ⟨b,h⟩ := echoing tune.good (valid_fan u front f) a n
    (fun t => seated (rail t).some g back u tune r)
  intro p i z hz
  exact Twins.step h e (Probe.axis (none : Option x.F))
    (Last.top_open e f (u.support e) o.ready.fits.saddle.pos_x) p i hz

omit back a n

variable [Probe.FundingAPI]

-- Faster unification of enhanced pack and vertex components
set_option backward.isDefEq.lazyProjDelta false

theorem Tuned.cash {q : Award x y}
    (guarantee : Guaranteed o.links q) (pay : o.k = rate q)
    (admit : ∀ᶠ a in 𝓝[>] (0:ℚ), ∃ t : Ticket o, t.a = a)
    {inp Z} (sunrise : Sunrise x w o.hearer inp Z) :
    w.Cash o.p o.P.bids o.P.reader o.z o.links q o.sat inp Z := by
  obtain ⟨d,D,g,k,width,f,join,A,a,X,X',⟨r⟩,⟨r'⟩,realizes⟩ := sunrise
  rintro N n G ⟨back⟩
  have high (e) : ∀ᶠ p in probeHigh d.d, Warm (c.score (crowd o)) g e p :=
    high_surtitles f join e (u.support e) o.ready.fits.saddle.pos_x g k
      tune.good.score (fun _ => id)
      (stairs front u tune back a n k f r' e)
  have valid : (seating (d.opened w)).Valid := by
    refine ⟨u.wide d, _,front _ _,fun e => ?_⟩
    filter_upwards [high e] with p h using h.choose
  choose F rail using fun t => u.rail t g
  obtain ⟨_,t,_⟩ := admit.exists
  let : Nonempty (Ticket o) := ⟨t⟩
  let T := fun a => Classical.epsilon fun t : Ticket o => t.a = a
  have right : ∀ᶠ a in 𝓝[>] (0:ℚ), (T a).a = a :=
    admit.mono (fun _ => Classical.epsilon_spec)
  have ride : Tendsto T (𝓝[>] (0:ℚ)) (crowd o) :=
    tendsto_comap_iff.mpr (tendsto_id.congr' (EventuallyEq.symm right))
  refine guarantee _ u.askable _ n.metal.complete _ inferInstance G _ ?_ _ _ realizes
  refine ⟨o.L,d.d,F ∘ T, ?_, ?_⟩
  · filter_upwards [right] with a e
    intro p
    let q := Probe.bundle d.d p
    refine ⟨(T a).libretto (d.f.obj q), ((T a).value _).trans (g.rank q), ?_,
      ⟨(rail (T a)).some.iso q⟩⟩
    exact ((T a).bill _ _ (width q) (g.yaw q)).trans (by rw [e]; rfl)
  · intro z hz b
    have k := chorus tune.good valid a n (fun t => seated (rail t).some g back u tune r)
      (front _ _) high (z := fun _ => z) (fun _ => hz) b
    refine (k.comp ride).congr' ?_
    filter_upwards [right] with y e
    have price : (T y).mass = rate q y := by rw [Ticket.mass,e,pay]
    dsimp only [Function.comp_apply]
    rw [price]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
