module

public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.PriceDefs

/-! # Seal data -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG

/-- A generator presentation to be sealed: shape and diagram in a tester
  with a family of prices. The shape can be a free quiver. -/
structure SealBase where
  K : Shape
  T : DGCat.{0}
  [stable : Stable T]
  eval : Diag K T
  I : Type
  price : I → Price T.triCat

attribute [instance] SealBase.stable

/-- Candidate for the universal sealed envelope of the given presentation. -/
structure Seal (B : SealBase) where
  S : DGCat.{0}
  [stable : Stable S]
  gen : Diag B.K S
  test : Enh S B.T
  price : B.I → Price S.triCat

attribute [instance] Seal.stable

namespace Seal

/-- Whether to allow direct and/or inverse summits when sealing.
`.finite`: neither; `.direct`: direct summits only; `.full`: both. -/
inductive Mode
  | finite | direct | full

def Mode.up : Mode → Prop
  | finite => False
  | _ => True

def Mode.down : Mode → Prop
  | full => True
  | _ => False

instance : Preorder Mode where
  le x y := (x.up → y.up) ∧ (x.down → y.down)
  le_refl _ := ⟨id,id⟩
  le_trans _ _ _ h k := ⟨fun p => k.1 (h.1 p), fun p => k.2 (h.2 p)⟩

end Seal

end OAI.NumberTheory.Langlands.LatticeModifications
