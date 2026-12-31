module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Place
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Geometry from Primed. Supply Buoys even at sparse widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

namespace Primed
open Stereo
open scoped Topology
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}

variable (h : Primed U p s F m)

include h

lemma aboard : Aboard (m.station U F) (x.lamp m) :=
  h.age.choose_spec.aboard

lemma ne : F.Nonempty := h.age.choose_spec.nonempty

lemma ci : U.CI := by
  obtain ⟨_,g⟩ := h.aboard.stock.has_opening
  exact ⟨_,g.1⟩

lemma retune : (m.station U F).Retune := by
  refine ⟨?_,h.aboard.stock.inflating,h.ne,Station.byAddress_spare _ rfl⟩
  obtain ⟨_,a⟩ := h.age
  filter_upwards [a.decks.valid.tuned a.decks.covers, a.decks.kit] with i g e
  rw [← e] at g
  exact g

local notation "L" => x.harbor U F m
local notation "S₀" => m.station U F

lemma pump {a : Sticker I} (ha : a.Focal S₀) {c : ℝ} (hn : 0 ≤ c) :
    ∃ w : I → K,
      (∀ᶠ i in U.f, (x i).rank (w i) * (S₀).unit a.mark i = c) ∧
      Buoy.Valid L ⟨a,w⟩ ∧ Afloat L ⟨a,w⟩ c := by
  have : ∀ᶠ i in U.f, ∃ w, (x i).rank w * (S₀).unit a.mark i = c := by
    filter_upwards [h.wide] with i wi
    have p := (S₀).unit_pos a.mark i
    obtain ⟨X,e⟩ := (x i).bench.has_rank _ (div_nonneg hn p.le)
    obtain ⟨w,r⟩ := wi X
    exact ⟨w, by rw [r,e,div_mul_cancel₀ _ p.ne']⟩
  obtain ⟨w,e⟩ := U.eventually_exists.mp this
  exact ⟨w,e,buoy_valid h ha (tendsto_const_nhds.congr' (e.mono fun _ h => h.symm))⟩

lemma adjusted : (S₀).Adjusted :=
  Theme.Records.adjusted h.age.choose_spec.decks

lemma focal :
    ∃ d, FinalMarker U m.kit F d ∧
      ∀ q, F.White q → ∃ B, Sticker.Focal ⟨B,d,q⟩ S₀ ∧ ∀ᶠ i in U.f, (B i).width = q := by
  obtain ⟨d,g,w⟩ := Placeable.exists_final (s := S₀) h.aboard.stock
  refine ⟨d,g,fun q wq => ?_⟩
  obtain ⟨A,v,y,_⟩ := w.place h.adjusted wq
    (w.spare.mono (Eventually.of_forall fun _ => Finset.empty_subset _))
    (Eventually.of_forall fun _ => Kit.empty_before _ _)
  obtain ⟨B,f,e⟩ := ammo h.retune rfl v.toMark (v.forMark.mono fun _ h => h.2.1)
  exact ⟨B,f,(e.and y).mono fun _ h => h.1.trans h.2⟩

lemma buoys :
    ∃ d, FinalMarker U m.kit F d ∧ ∀ q, F.White q → ∀ c, 0 ≤ c →
      ∃ t : Buoy I K, t.fare = q ∧ t.mark = d ∧ t.Valid L ∧ Afloat L t c ∧
        ∀ᶠ i in U.f, (t.bag i).width = q := by
  obtain ⟨d,g,f⟩ := h.focal
  refine ⟨d,g,fun q wq c n => ?_⟩
  obtain ⟨B,v,y⟩ := f q wq
  obtain ⟨a,_,i,s⟩ := h.pump v n
  exact ⟨_,rfl,rfl,i,s,y⟩

variable [Serre.Available.{0}]

lemma hasGeo : Nonempty (Geo L) := by
  obtain ⟨v,cal,cont⟩ := h.calories
  refine ⟨⟨v,cal,cont,cal.worthy,rfl,fun w => ?_,?_⟩⟩
  · obtain ⟨c,s,_⟩ := w.swell h
    exact ⟨c,s⟩
  · obtain ⟨d,_,f⟩ := h.buoys
    refine ⟨d,fun q wq c n => ?_⟩
    obtain ⟨t,a,b,v,s,_⟩ := f q wq c n.le
    exact ⟨t,a,b,v,s⟩

def geo : Geo L := Classical.choice h.hasGeo

lemma vol_eq {q : Qty} {v₁ v₂} (wh : F.White q)
    (h₁ : Worthy S₀ (x.lamp m) v₁) (h₂ : Worthy S₀ (x.lamp m) v₂) :
    v₁ q = v₂ q := by
  obtain ⟨_,g⟩ := h.geo.stores
  obtain ⟨_,rfl,_,_,a⟩ := g q wh _ zero_lt_one
  simpa only [one_mul] using (h₁.price a).symm.trans (h₂.price a)

end Primed

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
