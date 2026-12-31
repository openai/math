module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.Zoom.Zoom
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

/-! # Inputs to the chamber ray analysis -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Filter Lab
open scoped Topology

class RayGear : Prop where
  cat {G : Geo finiteKit} {X : L} (x y : State G X) {t : ℝ} :
    t ∈ Set.Icc (0:ℝ) 1 → IsComparisonPoint x y t (interp x y t)
  radial {G : Geo finiteKit} {X : L} (x : State G X) {u v t : ℝ} :
    u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    interp (interp 0 x u) (interp 0 x v) t = interp 0 x ((1-t)*u+t*v)
  stretch {G : Geo finiteKit} [IsCone G] {X : L} (x : State G X) {t : ℝ} :
    0 ≤ t → dist (dilate t x) 0 = t * dist x 0

  sun_contract {G P : Geo finiteKit} [IsCone G] (S : Solar G P)
      {X : L} (x : State G X) {t r : ℝ} :
    0 ≤ t → r ∈ Set.Icc (0:ℝ) 1 →
    interp 0 (S (dilate t x)) r = S (dilate (r*t) x)
  sun_mid {V : Type} (W : World finiteKit V) [WorldLaw W]
      (v : V) (hv : 0 < W.wt v)
      {X : L} (x y : State W.gen X) (hx : W.height x < ⊤) (hy : W.height y < ⊤)
      (d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun u : ℝ => interp 0
        (interp (W.sun v (dilate (2*(u+d)) x)) (W.sun v (dilate (2*(u+d)) y)) (1/2)) (t/u))
      atTop (𝓝 (W.sun v (dilate t (coneAdd x y))))

  zoom_emit {G : Geo finiteKit} (Z : Zoom G)
      {X : L} {A : AL} {f : Map X A.lab} {x : State G X}
      {r : ℕ → State G A.lab} {q : State Z.geo A.lab} :
    Z.ul.Rep r q →
    (∀ᶠ n : ℕ in atTop, Emit A f (interp 0 x (Zoom.t n)) (r n)) →
    Emit A f (Z.cool x) q
  zoom_anchor {G : Geo finiteKit} (Z : Zoom G) (X : L) (s : ℝ) :
    Z.ul.Rep (fun n => anchor G X (Zoom.t n * s)) (anchor Z.geo X s)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
