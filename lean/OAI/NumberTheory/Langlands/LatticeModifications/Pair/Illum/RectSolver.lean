module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
public import OAI.NumberTheory.Langlands.Stock.Inert

/-!
# Lowering rectangle-descendability

Physical pair Gallery prequalification (rectangle wirebank,
after arithmetic fusion) for any one pair at any one sufficiently wide
bigger width and any fixed mask implies the same at any pair at the
smaller width. The widths needn't differ strictly positively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

set_option autoImplicit false
open Tide Stereo

class RectSolver : Prop where
  lower
    {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}
    {m : f.records I} {p : (f.years I).Buttons} {s : ℕ → ℕ} {t : Twin}
    {σ : Strait t} {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
    (e : Echo U f.W) (hi : f.W.Inert)
    (re : Ready U p s t m) (ss : σ.Sound)
    (ac : Tide.Active σ m r)
    {x : Pearl f U m t.fx} {y : Pearl f U m t.fy}
    (lo : σ.Wide (x.fare+y.fare))
    {X : Pearl f U m t.fx} {Y : Pearl f U m t.fy}
    (h : x.fare+y.fare ≤ X.fare+Y.fare)
    (z : Z)
    (k : ∀ p, (f.see U).sub p = (X.slate.fuse Y.slate).pull (r.k (X.fare+Y.fare) _ z) →
      stepBank U _ p 0) :
    ∀ p, (f.see U).sub p = (x.slate.fuse y.slate).pull (r.k (x.fare+y.fare) _ z) →
      stepBank U _ p 0

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
