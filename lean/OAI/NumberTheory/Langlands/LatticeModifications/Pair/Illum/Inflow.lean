module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MoonFinder.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Inflation
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Recipe.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Seats

/-!
# Quoting a paid wage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Stereo
set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {H F G : Face}
  {p : Bay F} {q : Bay G} {wide : Qty → Prop} {k : ℚ}
  {τ : XP.Narrow (f.years I)} {c : Seal.Mode}
  {B : MoonFinder f U F m c τ k}
  {v V : Qty → ℝ}

omit [Serre.Available] [Db.Law] in
lemma swarm_onSlots {S : Finset ℕ} (e : H.onSlots S = F)
    {x} {b : PIT.Batch (f.press m).N} :
    Swarm ((m.station U H).onSlots S) x b ↔ Swarm (m.station U F) x b := by
  subst F
  constructor <;>
    rintro ⟨⟨⟨y,⟨A,B,C,D⟩,E⟩, J,K⟩, g,h⟩ <;>
    exact ⟨⟨⟨y,⟨A,B,C,D⟩,E⟩, J,K⟩, g,h⟩

omit [Db.Law] in
lemma flavor_onSlots {S : Finset ℕ} (e : H.onSlots S = F)
    {r : Portion U (f.lamp m)} {x b} (fl : Flavor (m.station U F) r x b) :
    Flavor ((m.station U H).onSlots S) r x b where
  length h := fl.length ((swarm_onSlots e).mp h)
  sends h k := fl.sends ((swarm_onSlots e).mp h) ((swarm_onSlots e).mp k)

namespace MoonFinder

abbrev ratio (B : MoonFinder f U F m c τ k) (v : Qty → ℝ) (x : Qty) (b : ℚ) :=
  B.tag x b / v x

variable {Z : Type}

variable (pair : Avenue H wide p q) (hi : B.Coupon v)
    {recipe : Recipe U (f.lamp m) Z} {r : Qty → Z → ℝ} {fee : Qty → ℚ → Z → ℝ}
include pair hi

lemma Coupon.elastic (cv : Continuous v) (cV : Continuous V)
    (cf : ∀ b z, ContinuousOn (fee · b z) {x | Aim wide p k x b}) :
    Elastic (Aim wide p k) (quotation p V (B.ratio v) r fee) :=
  elastic_quote pair cV
    (fun _ => (B.cont.comp (continuous_id.prodMk continuous_const)).continuousOn.div
      cv.continuousOn fun _ h => (hi.cal.pos h).ne')
    cf

lemma Coupon.pays [GeneralizedBooleanAlgebra Z]
    (cal : Calories (m.station U H) (f.lamp m) V)
    (peel : Peeler (m.station U H) (f.lamp m) (lane p) (lane q))
    (good : recipe.Good (m.station U H) wide r)
    [U.CI]
    (seats : Wage.Seats (m.station U H) (recipe.bonus wide p k B.fiber))
    (charge : Wage.Charges (m.station U H) (recipe.bonus wide p k B.fiber) fee) :
    Wage.Pays (m.station U H) (recipe.bonus wide p k B.fiber)
      (quotation p V (B.ratio v) r fee) := by
  have : (m.station U H).U.CI := ‹U.CI›
  have dual {x a y n c} (u : Swell (f.press m) (m.station U H) x a y n c) :=
    cal.tandem (Swell.swarm u le_rfl) (lane p) (lane q)
  constructor
  · intro x b a y n c w u
    change Aim wide p k x b at w
    refine ⟨good.earns w.wide u, ?_, charge.earnings seats w u⟩
    have fl := flavor_onSlots pair.fx (hi.flavor ((w.project pair).live pair.run hi.fee))
    exact (peel.peel_length fl (dual u)).trans (by erw [cal.worthy.price u, mul_assoc]; rfl)

  · intro b x a y n c x' a' y' n' c' w u w' u' xx yy f
    change Aim wide p k x b at w
    change Aim wide p k x' b at w'
    refine ⟨good.sends w.wide u w'.wide u' xx yy f, peel.peelSends (dual u) (dual u') ?_ f⟩
    refine hi.sends ((w.project pair).live pair.run hi.fee) ((w'.project pair).live pair.run hi.fee) ?_
      ((swarm_onSlots pair.fx).mp (peel.swarm (dual u))) ((swarm_onSlots pair.fx).mp (peel.swarm (dual u')))
    intro i
    simp only [Qty.onSlots]
    split
    · exact xx i
    · exact le_rfl

end MoonFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
