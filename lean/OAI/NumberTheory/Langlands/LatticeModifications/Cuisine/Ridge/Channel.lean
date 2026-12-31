module

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bight
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Paste
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rain
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Scout
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve

/-!
# Common wet payment chamber: lending renewal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
variable {n : T.Records} {q : y.Buttons}
variable {τ : XP.Narrow x} {υ : XP.Narrow y}
variable {F H : Face} {a : ℚ}
variable {G : Face} {wide : Qty → Prop} {α : Bay F} {β : Bay G}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {r : Recipe U (x.lamp m) Z} {r' : Recipe V (y.lamp n) Z}
variable {B : Bight (x.harbor U H m) (y.harbor V H n)}

open PaidPlan
local notation "w₁" => wage m wide α τ a r
local notation "w₂" => wage n wide α υ a r'
local notation "s₁" => m.station U H
local notation "s₂" => n.station V H
local notation "v₁" => x.viewer m
local notation "v₂" => y.viewer n

lemma channel
    (br : Bridge B)
    (hx : Primed U p s H m) (hy : Primed V q s H n)
    (live : Live s₁ r wide) (live' : Live s₂ r' wide)
    (av : Avenue H wide α β)
    (plan : PaidPlan.Plan m H wide α β τ a r) (plan' : PaidPlan.Plan n H wide α β υ a r')
    (rx : Rain U p s m τ F a) (ry : Rain V q s n υ F a)
    (gx : Primed U p s G m) (gy : Primed V q s G n)
    (pass : B.Pass wide r r')
    (cut : ∀ {z b A u d c A' i}, Aim wide α a z b →
      Swell (x.machine m) s₁ z A u d c → B.spots A A' i →
      Paints B.L B.R i ((w₁).cut z b A) ((w₂).cut z b A'))
    (wet : ∀ g, Mirror B (drops τ F m g) (drops υ F n g))
    (dry : Mirror B (yearPolicy p m) (yearPolicy q n)) :
    ((w₁).Lasts s₁ v₁ (first m τ a U F) ↔ (w₂).Lasts s₂ v₂ (first n υ a V F)) ∧
    ((w₁).Lasts s₁ v₁ (second m x U G) ↔ (w₂).Lasts s₂ v₂ (second n y V G)) := by
  have : U.CI := ci hx
  have : V.CI := ci hy
  let X := hx.geo
  let Y := hy.geo
  obtain ⟨_, earn, _⟩ := live
  obtain ⟨_, earn', _⟩ := live'
  have loan (u : Cuisine.Route (x.machine m))
      (valid : ∀ {n y g} {φ : Flight _ n}, u.Works y g φ → φ.Valid s₁ y)
      (step : ∀ {z b y g}, u.pitch y g → Aim wide α a z b → Aim wide α a (z+y) (b+g)) :
      Loan B w₁ w₂ u (Aim wide α a) := by
    refine loan_of_pass br X Y hx.age.choose_spec.nonempty (fun h => av.white h.wide)
      (fun h => ⟨h,h⟩) valid ?_ (fun h sw => ?_) (fun h sw => ?_)
      (fun h sw i => ⟨pass h.wide sw i, cut h sw i⟩)
    · intro z b n y g _ h k v
      induction level v with
      | zero => simpa
      | succ n ih =>
        rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
        exact step h.1 ih
    · exact full (earn.earns h.wide sw)
    · exact full (earn'.earns h.wide sw)
  constructor
  · have L := loan (first m τ a U F) (fun h => expand h.2.1 av.subset)
      (fun p k => av.advance k p)
    exact L.iff_regular br X Y (rain_escorts rx ry av.subset wet)
      (fun _ _ => id) (fun _ _ => id) plan.wet plan'.wet
  · have L := loan (second m x U G) (fun h => expand h.2.1 av.symm.subset)
      (fun p k => by
        rw [p.2, add_zero]
        exact av.keep k p.1.supports p.1.nonneg)
    exact L.iff_regular br X Y (dry.escorts_dry gx gy av.symm.subset)
      (fun _ _ => id) (fun _ _ => id) plan.dry plan'.dry

omit [Serre.Available] in
private lemma src_eq {C : Ac} {X Y X' Y' : C} {f : Mor X Y} {g : Mor X' Y'}
    (e : ArrowEq f g) : X = X' := by cases e; rfl

lemma drops_rise {G : Face} {n : S.Records}
    (hx : Primed U p s H m) (hy : Primed U p s G n) (rise : Rise U H m G n)
    (align : ∀ᶠ i in U.f, (τ i).Aligns F (m i) (n i)) (g : ℚ) :
    Mirror (Bight.rise x U H m G n) (drops τ F m g) (drops τ F n g) := by
  refine mirror_rise hx.geo hx hy rise ?_
  filter_upwards [align] with i h
  rintro A sub v ⟨fit,pl,p,rk⟩
  obtain ⟨v',e,p'⟩ := h.reissue g A sub fit pl v p
  refine ⟨v',e,fit,pl,p',?_⟩
  rw [← src_eq e]
  exact rk

lemma drops_calendar {b : U.Branch V} {k : Calendar x b y}
    (e : k.Match m n) (h : (k.harbor H m n).Plugged)
    (spark : ∀ᶠ i in U.f, ∀ ok g A, A ⊆ (m i).tray.kit.tokens → A.Fits F → A.Plain →
      ∀ v, τ.punch m i g A v → (x i).bench.rank v.carrier = 1 →
        ∃ v', ((k.day i).foot (m i) n ok).grade.MoverRel v v' ∧ ∀ᶠ j in (b.over i).f,
          υ.punch n j g A (v' j) ∧ (y j).bench.rank (v' j).carrier = 1)
    (g : ℚ) :
    Mirror (Bight.lens h) (drops τ F m g) (drops υ F n g) := by
  apply mirror_lens
  · exact e.tray.mono fun j eq => (congrArg (fun t => (Tray.kit t).tokens) eq).ge
  · refine (spark.and e.accepts).mono ?_
    rintro i ⟨sp,ok⟩
    refine ⟨ok,?_⟩
    rintro A sub v ⟨fit,pl,p,rk⟩
    obtain ⟨v',hr,h⟩ := sp ok g A sub fit pl v p rk
    exact ⟨v',hr,h.mono fun _ h => ⟨fit,pl,h⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
