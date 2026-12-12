module

public import OAI.Yamabe.Index.EllipticSymbol
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.MeasuredManifold

/-!
# Block maps between elliptic symbols

A block entry acts on sections by a local change of variables and a fiber map. The change of
variables must be submersive near the support of the entry.
-/

namespace OAI

@[expose] public noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Index.Excision

open Manifolds Function Filter Topology
open scoped NormedInstances

venue X E4
venue Y E4

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (X V W) in
/-- A bundled elliptic symbol. -/
structure BundledSymbol where
  P : VectorBundle X V
  Q : VectorBundle X W
  σ : X → (E4 →L[ℝ] ℝ) → V → W
  elliptic : EllipticSymbol P Q σ

def BundledSymbol.index (s : BundledSymbol X V W) : ℤ := symbolIndex s.P s.Q s.σ

variable (X Y V W) in
/-- Pointwise maps over `baseMap` between two pairs of bundles. -/
structure SymbolMap where
  baseMap : Y → X
  left : Y → V →L[ℝ] V
  right : Y → W →L[ℝ] W

/-- Smooth and intertwining, over a smooth submersion. The submersion
condition is only needed near support. -/
def SymbolMap.Valid (m : SymbolMap X Y V W) (s : BundledSymbol X V W)
    (t : BundledSymbol Y V W) : Prop :=
  ∀ y,
    (m.left =ᶠ[𝓝 y] 0 ∧ m.right =ᶠ[𝓝 y] 0) ∨
    (SmoothAt ⊤ m.baseMap y ∧ Surjective (diff m.baseMap y) ∧
      ((s.P.pull m.baseMap).hom t.P).SmoothSectionAt ⊤ m.left y ∧
      ((s.Q.pull m.baseMap).hom t.Q).SmoothSectionAt ⊤ m.right y ∧
      ∀ ξ v, t.σ y (ξ ∘L diff m.baseMap y) (m.left y v) = m.right y (s.σ (m.baseMap y) ξ v))

def SymbolMap.mapDomainSection (m : SymbolMap X Y V W) (u : X → V) : Y → V := fun y => m.left y (u (m.baseMap y))

def SymbolMap.mapCodomainSection (m : SymbolMap X Y V W) (u : X → W) : Y → W := fun y => m.right y (u (m.baseMap y))

variable (X Y V W) in
/-- A 2×2 block matrix of pointwise bundle maps. -/
structure Block where
  xx : SymbolMap X X V W
  xy : SymbolMap Y X V W
  yx : SymbolMap X Y V W
  yy : SymbolMap Y Y V W

namespace Block

variable (a : Block X Y V W)

structure Valid (s : BundledSymbol X V W) (t : BundledSymbol Y V W)
    (s' : BundledSymbol X V W) (t' : BundledSymbol Y V W) : Prop where
  xx : a.xx.Valid s s'
  xy : a.xy.Valid t s'
  yx : a.yx.Valid s t'
  yy : a.yy.Valid t t'

def left (u : (X → V) × (Y → V)) : (X → V) × (Y → V) :=
  (a.xx.mapDomainSection u.1 + a.xy.mapDomainSection u.2, a.yx.mapDomainSection u.1 + a.yy.mapDomainSection u.2)

def right (u : (X → W) × (Y → W)) : (X → W) × (Y → W) :=
  (a.xx.mapCodomainSection u.1 + a.xy.mapCodomainSection u.2, a.yx.mapCodomainSection u.1 + a.yy.mapCodomainSection u.2)

end Block

end Yamabe.Index.Excision

end

end OAI
