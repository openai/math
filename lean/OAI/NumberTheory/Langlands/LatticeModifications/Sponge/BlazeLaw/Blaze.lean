module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Heatwave

/-!
Bonfire receipt for Flames.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

open Pair.Illum Cuisine Supply Tide Stereo Exchange Borealis Filter DG
open scoped Ac

def BlazeLaw [Serre.Available.{0}] [Db.Law] : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {f : Starlight} {m : f.records I}
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
    {area : Z → ℝ} {κ : ℝ} {t : Twin} {σ : Strait t}
    {p : (f.years I).Buttons} {d : ℕ → ℕ} {fee : PIT.Qty → Z → ℝ}
    {e : Spool f U} {c c' : Seal.Mode},
    f.W.Inert → Ready U p d t m → σ.Sound →
    r.Good (m.station U t.face) σ.Wide fee →
    Mask.Add area → (∀ z, 0 ≤ area z) → 0 ≤ κ →
    Bonfire (m.station U t.face) r σ area κ →
    ∀ (y : Bare e t.fx m c σ.left.Wide)
      (x : Bare e t.fy m c' σ.right.Wide) rate dim,
    ∃ wx wy, x.allows wx ∧ y.allows wy ∧ (∀ k ∈ t.fx, 0 < wy k) ∧
      Flames (auction r rate y.mount y.lens y.isOpen x.mount x.lens x.isOpen)
        area κ dim (fun (i : x.Eye) => i.w = wx)
        (fun v (j : y.Eye) => j.w = v • wy)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
