module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit.SpanAir
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Luster
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Display.Frame

/-! A light display in the product year. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Yarn

open Rees PIT

variable [Serre.Available.{0}] {I T : Type} {V : Type} {E : V → V → Type}

variable (S : UFrame T) (U : UFrame I) (p : I → PIT.Film)

abbrev base := (amber U p).C
abbrev cloth := Knit.outer S (haze U p)
abbrev lamps (T : Type) := p ∘ (Prod.snd : T × I → I)
abbrev glow := (cloth S U p).flat
abbrev court := base (S.prod U) (lamps p T)
abbrev lens : AF (court S U p) (glow S U p).world :=
  light (S.prod U) (lamps p T)

abbrev press : AF (stage S (base U p)) (court S U p) :=
  Luster.resinMerge (Knit.prodIndex S U) (fun _ => p)

abbrev weave (X : T → Track E (haze U p).world) : Track E (glow S U p).world where
  obj v := (cloth S U p).air.obj fun t => (X t).obj v
  map e := (cloth S U p).air.map fun t => (X t).map e

variable {S U p} {X : T → Track E (haze U p).world}
    (x : ∀ t, Display (light U p) (X t))
    (fit : Track.Fits S (fun t => (x t).ratio))

lemma push_map (Y : T → Track E (base U p)) (hy : Track.Fits S Y)
    {v w} (e : E v w) :
    (lens S U p).map (((Track.limit S Y hy).post (press S U p)).map e) =
      (cloth S U p).air.map (fun t => (light U p).map ((Y t).map e)) :=
  Luster.light_map (Knit.prodIndex S U) (fun _ => p)
    ((Track.limit S Y hy).obj v) ((Track.limit S Y hy).obj w)
    (fun t => (Y t).map e)

def fold : Display (lens S U p) (weave S U p X) where
  ratio := (Track.limit S _ fit).post (press S U p)
  q v := (cloth S U p).span (fun t => (x t).q v)
  natural e := by
    rw [push_map]
    apply (cloth S U p).span_square
    exact fun t => (x t).natural e

lemma fold_hi (v) : (fold x fit).hi v =
    (cloth S U p).air.cut (fun t => (x t).hi v) :=
  (cloth S U p).span_hi _

lemma fold_lo (v) : (fold x fit).lo v =
    (cloth S U p).air.cut (fun t => (x t).lo v) :=
  (cloth S U p).span_lo _

lemma press_equiv : (press S U p).IsEquiv := Merge.prod_isEquiv ..
lemma press_scales : (press S U p).Scales 1 := Merge.scales ..

end Yarn
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
