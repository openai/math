module

public import OAI.NumberTheory.Langlands.Law.InkAPI
import OAI.NumberTheory.Langlands.Law.Print.Dots
import OAI.NumberTheory.Langlands.Law.Print.Near
import OAI.NumberTheory.Langlands.TransversePair

/-! # Closure: InkAPI -/

public section

namespace OAI.NumberTheory.Langlands.Law

theorem InkAPI.proved : InkAPI := by
  have := Transverse.pairAPI
  constructor
  · intro A _ _ _ _ h κ _ Y r hn hu
    choose s hs using fun t => Print.good h (hn t) (hu t)
    refine ⟨s,fun t => (hs t).setting,?_⟩
    intro K _ _ _ _ j hj ι _ a p club P hp X x hx δ hd
    have many : Plenty K := by
      intro u hu
      obtain ⟨Z,hZ⟩ := h.all_sizes _ hu
      exact ⟨_, (hj.len_eq Z).trans hZ⟩
    obtain ⟨Q,hq,b,z,e,t⟩ := Print.certs hj club many hp hn hu
      (fun t => (Print.score_image (a t) x).trans (hx t)) (half_pos hd)
    exact ⟨Q,hq,b,z,congrFun e,fun i => (t i).near hj hq many (hs i) hd.le⟩
  · intro A _ _ _ Y s r hs K _ _ _ j hj H _ _ S hm ι κ _ _ a t X z
    exact Plate.read S j a t z hm hj hs

end OAI.NumberTheory.Langlands.Law
