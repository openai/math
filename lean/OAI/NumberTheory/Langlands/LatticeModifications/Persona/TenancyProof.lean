module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.TenancyLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Rent
import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Domain.Radius
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Pawn
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Satin
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Ticket

/-!
# Enforcing lease terms

Positive aperture and the weathered clearance issue a working budget radius.
Thus the landlord can use its stored aperture on both sides,
for all masks. Use

* bill Award;
* empty appointment at an honored rig for the chosen chip only.

Opening gives agency and rent eligibility on approved kits.
Splice and trade are at the head itself; no uniform splice assumption
across appointments.

This is still before role choices.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open ArithmeticShtukas
open Lander Author Mandate BoxOffice
open scoped Ac

open Wall AG AG.Space Clearance Mountain

private lemma inhabitedTail {R : Roster} {S : Wall.Shape R} {A : Ordnance S} (h : A.Epoch) :
    (Filter.atTop (α := A.Rig)).NeBot := by
  have : Nonempty A.Rig := h.armed.policy.inhabited
  have : IsDirectedOrder A.Rig := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨z, x, y⟩ := h.armed.policy.upper x y
    exact ⟨z, Ordnance.bunker_below.mp x, Ordnance.bunker_below.mp y⟩
  exact inferInstance

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} [HaveLocale]

private lemma till_mint {U} (t : l.Till U) : l.Mint (l.chip U t) :=
  ⟨1, fun _ => U, fun _ => t, fun _ => 1, by simp⟩

private lemma token {Ω : Worth.Mask S} {A U} (t : l.Till U)
    (small : IsCompact (closure A)) (clear : Gold.Clear l A Ω) (sub : U ⊆ A) :
    ∃ u : Token (l.setting Unit), Gold.Prong l Ω u.U ∧ l.maproll (l.chip U t) = u.weight := by
  let := (l.setting Unit).action
  obtain ⟨u, e, weight⟩ := t.token
  refine ⟨u, Gold.Prong.focus u.coin small clear ?_, weight⟩
  exact fun x hx => sub ((Set.ext_iff.mp e (fun _ => x)).mp hx)

end

variable [DayLaw] [Lab.BookLaw] [SealLaw] [ClerkLaw]

public theorem letsUponClerk : LeaseLaw := by
  constructor
  intro F _ _ S p l y I U K _ E s P _ L R C _ _ _ _ V tape b
    _ _ _ _ _ _ _ _ _ _ _ _ _ a B D o r X Y opening weather tenants
  obtain ⟨H, f, c, high, house, paidX, paidY⟩ := tenants
  obtain ⟨radius, hr⟩ := (weather.ordered.domain.radius (k := 1 / 4) (by norm_num)).exists
  obtain ⟨cx, cy⟩ := hr.both house.aperture.ge opening.good H weather.sunny.red
  have eligible := fun d {k} (hk : Kit.Fits k) => opening.rentable high.toGood d r hk
  obtain ⟨base, _⟩ := H.k.nonempty
  have := inhabitedTail H.k.epoch
  refine ⟨H, budget f radius, high, ?_, ?_⟩
  · intro Ω u v δ pos mx my nn gap
    obtain ⟨x, h⟩ := (opening.agency.award weather.rational high weather.good weather.full pos
      house.store cx cy mx.spanned my.spanned nn gap).exists
    obtain ⟨y, board, px, py, owedX, owedY, ok⟩ := h.exists
    refine ⟨x, y, board, px, py, ok, fun k hk => ?_, fun k hk => ?_⟩
    · rw [← paidX k hk _ mx]
      exact (eligible false hk).counts owedX
    · rw [← paidY k hk _ my]
      exact (eligible true hk).counts owedY
  · intro Ω A U t pos small clear sub
    obtain ⟨u, prong, fee⟩ := token t small clear sub
    obtain ⟨_, width⟩ := cx
    obtain ⟨x, g, pay⟩ := (house.store.serves (d := false) width.lifts u).exists
    obtain ⟨board, ok⟩ := opening.agency.empty weather.rational opening.good high
      weather.good weather.full pos x base (budget f radius) (δ := 0) le_rfl
    refine ⟨x, base, board, _, _, g.s, ok, ?_, fun k hk => ?_⟩
    · have trade := house.store.tradeAll H.D.A rfl rfl house.store.portrait H.k.epoch
      obtain ⟨_, good, offer⟩ := weather.ordered.cert
      exact Glow.certificate_of_honors pay trade
        (BoxOffice.drawer_valid (H := H) (d := false) opening.good width.lifts) weather.good.pos_x
        (Gold.Satin.red opening.good weather.sunny.red good offer rfl)
        ⟨_, prong, _, _, _, trade, house.aperture.ge, ⟨_, house.splice⟩, pay.price⟩
    · rw [← paidX k hk _ (till_mint t)]
      exact (eligible false hk).countsSlip pay fee

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
