module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Fuel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Carol

/-!
# Burst version of rightful
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open _root_.CategoryTheory Sites LoomBundle

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}


open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape Forms

structure Ovation (P : Pseudo k Timed) [∀ i, IsPrest (P.obj i)]
    (U : Deco.Family P.total) : Prop where
  agrees (I : Cof) : U.restrict (P.incl ⟨right I⟩) = burst (rightMarks P I I.enumerate) True
  principal (I) : (rightMarks P I I.enumerate).Principal


open Canvas
variable [HaveComponent k] {C : Canvas k} {m : C.Prelude}

def encore (h : Canvas.Matched m) : Deco.Family C.span.total :=
  (Deco.Family.sew (P := C.sheet)
    (fun i => burst (partMarks m i.obj.obj) i.obj.obj.casing)
    (fun f => burst_map _ (h.selects f) (casing_mono f.base.base.ok))).restrict
      (Overlay.unroll C.deck)

theorem encore_leaf (h : Canvas.Matched m) (i) :
    C.asLeaf (encore h) i = burst (partMarks m i) i.casing := rfl

theorem ovation (h : Canvas.Matched m) (pr : Principals m) :
    Ovation C.span (encore h) :=
  ⟨fun _ => rfl,fun I => pr (right I)⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
