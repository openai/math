module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wound
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker.BreakerNumbers
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BreakerHalo
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.AngularLip
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Weather.CoilGuard
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Weather.CoilFirst

/-!
# Winding coils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

theorem winds (H : Axes R) : Winds H := by
  intro m hm
  obtain ⟨l,S,g,laws⟩ := Breaker.planned hm
  refine ⟨l,S,g,?_⟩
  intro s hs h u T i _ rate A X Z pz p k hk
  obtain ⟨sh,lg,t,v⟩ := laws s hs h
  have w : Weather i m t := ⟨hm,rate,v.cap,v.mesh⟩
  refine ⟨sh,lg,v.toTuning, Fin (2^musicBits m), inferInstance, inferInstance, u.coil m t,
    v.enough,v.cap,w.first u v.enough pz,?_,w.raw u v.enough,?_⟩
  · intro n hn nk
    obtain ⟨W,r,room,fit⟩ := v.step n hn nk
    exact ⟨r,W,room,fun j => fit.beat w u j hn nk⟩
  intro j B Y q F keep
  constructor
  · exact v.short.slide w v.enough pz keep _
      (fun _ _ e => (u.orient j).sep (e 0)) _
      (fun z y x _ _ d => (u.orient j).lip_skew z y x (d 0))
  · exact v.long.slide w v.enough p keep _
      (fun _ _ e => funext fun a => (u.orient j).sep (e a)) _
      (fun z y x _ _ d =>
        (u.orient j).lip_key (by positivity) (k x) (hk x) z y d)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
