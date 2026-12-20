module

public import OAI.NumberTheory.ShaAV.Taylor.PacketKit
import OAI.NumberTheory.ShaAV.Taylor.Good
import OAI.NumberTheory.ShaAV.Taylor.Pair

/-!
# Packet interpolation for marks

We now combine single-frame interpolation with low-cost separators.
In the mixed case we may have an extra test point with a different packet
cutoff; in this application that cutoff is `X.e`, thus including first jets.
The degree cost from separation for this extra test is only `X.e + 1`.
-/

namespace SAV.Packet

public instance packetKit [NNData] [MetricKit] : PacketKit where
  interpolate := by
    intro X _ _ _ e hs hd hg M _ z i hi sep _ m hL y hy
    have := good_of_disc X hs hd hg
    let f (a : M) : Frame X e := ⟨z a, i a, hi a⟩
    obtain ⟨P, hP, he⟩ := interpolate (fun a ↦ (f a).coords (m * X.e))
      (fun a ↦ (f a).spans (m := m) le_rfl)
      (fun {a b} h ↦ (f a).sep (f b) _ _ (sep h))
      hL
      (fun a ↦ Taylor.cut _ _ (pull (y a) (hy a)))
    exact ⟨_, hP.map (ball e).subtype, coeff_poly P,
      fun a ↦ (f a).fits _ (hy a) (he a)⟩
  mix := by
    intro X _ _ _ e hs hd hg M _ z i hi sep t j hj septr L m hL y hy v hv
    have := good_of_disc X hs hd hg
    let f (a : M) : Frame X e := ⟨z a, i a, hi a⟩
    let g : Frame X e := ⟨t, j, hj⟩
    obtain ⟨P, hP, he, he'⟩ := interpolate_test (fun a ↦ (f a).coords (m * X.e))
      (fun a ↦ (f a).spans (m := m) le_rfl)
      (fun {a b} h ↦ (f a).sep (f b) _ _ (sep h))
      (g.coords X.e)
      (fun a ↦ (f a).sep g _ _ (septr a))
      hL
      (fun a ↦ Taylor.cut _ _ (pull (y a) (hy a)))
      (Taylor.cut _ _ (pull v hv))
      (g.spans (m := 1) (by rw [one_mul]) L (by omega) _)
    exact ⟨_, hP.map (ball e).subtype, coeff_poly P,
      fun a ↦ (f a).fits _ (hy a) (he a), g.fits _ hv he'⟩

end SAV.Packet
