module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Scout
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve

/-!
# Narrowing

Get small renewal by bids on common flights.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Cuisine Tide Stereo Filter

open Ridge

variable {I : Type} {S : Theme I} {U : UFrame I} {m : S.Records}
  {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
  {F G : Face} {t u : Twin}

variable [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (x.lamp m) Z}
variable {σ : Strait t} {β : Strait u} (big : Ready U p s u m)
  (L : PairLeaf t u)
  (w : ∀ q, σ.Wide q → β.Wide q)
include big L w

lemma bids (f : Leaf F G) (g : Primed U p s G m)
    (k : BarePlan.Lasts m u.face β.Wide r G) :
    BarePlan.Bids m t.face σ.Wide r F := by
  have hx := (L.ready big).xy
  rintro y b ⟨hy,rfl⟩ d hd A hA
  have sm := f.primed g
  obtain ⟨_,_,mb,ok,-,v,e,free⟩ := scout_seeds t.face sm hy (fun _ v _ => v) hd hA
  have q := (scout_ok g sm.age.choose_spec.nonempty hy f.sub mb ok).1
  obtain ⟨l,hl⟩ := hx.geo.stores
  refine ⟨_,_,v.2,free,l,?_⟩
  rintro x b ⟨wx,rfl⟩ c hc
  obtain ⟨a,rfl,rfl,va,sw⟩ := hl x wx.1 c hc
  have fit := fits_old hx.age.choose_spec.nonempty e va
  refine ⟨_, ⟨⟨_,sw⟩,fit.1,fit.2⟩,?_⟩
  have honor := k _ y 0 _ _ q _ 0 ⟨w _ wx,rfl⟩ c _ ⟨⟨_,L.whole.swell sw⟩,fit.1,fit.2⟩
  exact ⟨fun v t e => ⟨(honor.edges v t e).1,(honor.edges v t e).2⟩,honor.clears⟩

lemma restricted [Bonanza] (z : σ.Sound) (k : Level β m r)
    (h : Async (m.station U t.face) t r σ.Wide) :
    Tide.Active σ m r := by
  have live := L.whole.live w k.live
  have sw : Switching (m.station U t.face) t r σ.Wide := Async.switching h
  have bl : BarePlan.Bids m t.face σ.Wide r t.fx := bids big L w L.left big.l k.kept.left
  have br : BarePlan.Bids m t.face σ.Wide r t.fy := bids big L w L.right big.r k.kept.right
  have b := Bonanza.pair (L.ready big) z live
  exact ⟨live, ⟨b.left.lasts sw bl,b.right.lasts sw br,b.lasts sw bl br⟩, sw⟩

omit big L w in
public theorem of_bonanza [Bonanza] : NarrowAPI where
  active big L z w := restricted big L w z

end OAI.NumberTheory.Langlands.LatticeModifications.Single
