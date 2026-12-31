module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas

/-!
# Signed-translation interface
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

namespace Canvas

variable {ι : Type} [Fintype ι]
    {M : Type} [NormedAddCommGroup M]
    {Y : Type} [MetricSpace Y] [Zero Y] {D : Canvas ι M Y}


structure Signed (D : Canvas ι M Y) (S : Vec ι → Prop) : Prop where
  neg {e f} (he : S e) (hf : S f) :
    pairing (D.minus e) (D.minus f) = ‖⟪e, f⟫_ℂ‖ ^ 2
  mixed (v : M) {x} (hx : x ≠ 0) {f} (hf : S f) :
    pairing (D.T v x) (D.minus f) = -(‖⟪x, f⟫_ℂ‖ ^ 2 / (‖v‖ ^ 2 + ‖x‖ ^ 2))
  sign (e) (he : S e) : ∃ p : Y,
    pairing p p = pairing (D.minus e) (D.minus e) ∧
    (∀ v x, x ≠ 0 → pairing (D.T v x) p = - pairing (D.T v x) (D.minus e)) ∧
    (∀ f, S f → pairing (D.minus f) p = - pairing (D.minus f) (D.minus e))

structure Laws (D : Canvas ι M Y) (S : Vec ι → Prop) : Prop where
  expand : D.Expands S
  group (v w : M) {x y} (hx : x ≠ 0) (hy : y ≠ 0) {e f} (he : S e) (hf : S f) :
    coneAdd (coneAdd (D.T v x) (D.minus e)) (coneAdd (D.T w y) (D.minus f)) =
      coneAdd (coneAdd (D.T v x) (D.T w y)) (coneAdd (D.minus e) (D.minus f))

class Translation : Prop where
  laws {ι : Type} [Fintype ι] {M : Type} [NormedAddCommGroup M]
    {Y : Type} [MetricSpace Y] [Zero Y] [CAT0Cone Y]
    {D : Canvas ι M Y} {S : Vec ι → Prop} : D.Signed S → D.Laws S

end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
