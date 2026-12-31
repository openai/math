module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.League
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Wizard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Deep
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Clear
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bitscope

/-!
# Every wealthy issuer activates the positive recipe.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply LongBridge Mandate Filter

open Lighthouse Custodian

variable [Serre.Available.{0}] [Wizard] [PrintingKit] [OpenWater]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r}

lemma Rich.league (h : Rich r c) (j : ℚ) : League r c j := by
  refine ⟨h.toFair, ?_⟩
  intro Ω pos
  obtain ⟨e,w⟩ := h.all Ω pos
  constructor
  · intro x a k ok
    obtain ⟨wx,ys,mark,sw⟩ := ok
    have fund := w.fund wx false
    have aud := audience sw
    have z : Swell M r.wheel x a ys mark k := swell_restyle sw _ _ _
    obtain ⟨b,bok,v,v'⟩ := w.aura.fare w.bank aud z.marked.badge z.mass fund
    refine ⟨w.aura.live aud false .zero, ⟨b,bok,v,?_⟩, (Clerk.clear w.bank w.aura aud false).1, ?_⟩
    · rw [← gross w.valid]
      exact v' j bok
    intro m le t ht R hR
    obtain ⟨T,tT,g⟩ := w.bank.deep_entry h.aboard w.stable aud hR m
      (Rat.cast_pos.mpr wx.pos) ht
    rw [inf_eq_right.mpr le] at g
    exact ⟨T,ht.trans tT,g⟩
  · intro x x' a a' k k' ok ok' f
    obtain ⟨wx,ys,mark,sw⟩ := ok
    obtain ⟨wx',ys',mark',sw'⟩ := ok'
    obtain ⟨T⟩ := Clerk.scope_exists Ω pos
    have parity := Wizard.parity h.aboard.wealth h.ci w.bank w.aura w.stable
    have nat := parity.natural T (audience sw) (audience sw') .zero wx.pos
      (w.fund wx false) (w.fund wx' false)
    exact ⟨_, fun i => (nat f i).symm⟩

theorem corona_of [ShadeTools] [Strike] : Corona where
  shines h j := (h.league j).shines

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
