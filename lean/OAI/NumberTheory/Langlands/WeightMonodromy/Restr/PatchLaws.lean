module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.Patch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import OAI.NumberTheory.Langlands.FinPlace.Phase

/-!
# Collision laws at the origin

Consequences of the wedge and rectangle API (`Skin.Good` in
`OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.Patch`) for collisions on a single window,
lifted to
the ambient ranked lattice. Laws here are stated at depth zero in that
window. No ultrafilter or coherence required in this block: parameters
satisfying a pointwise total order bound are allowed.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Real (exp)

namespace Skin

variable {V A G : Type} {R : Type*} (S : Skin G R)

def critical (P : PhaseData G) (w : ℝ) (X : Stack G) : R :=
  S.bend (X.band.profile w) (X.total w * (P.L / P.e))

structure Laws [Lattice R] [Ranked R] (W : World V A G) (v : V)
    (P : PhaseData G) (B : ℝ) : Prop where
  coincide {w u} (hw : 0 ≤ w) (hu : 0 ≤ u)
      {X Y : Stack G} (hX : X.Valid P W.span) (hY : Y.Valid P W.span)
      {j} (shift : X.Shift P j Y)
      (hwu : X.total w ≤ Y.total u) (fit : Y.total u ≤ B)
      {T} (hT : 0 ≤ T)
      (depth : T ≤ (Y.total u - X.total w) * (P.L / P.e) * exp (min X.l Y.l)) :
    S.rect (X.band.profile w) T ≤ S.rect (Y.band.profile u) T
  defect {w} (hw : 0 ≤ w) {X Y Z : Stack G} (hX : X.Valid P W.span)
      (fit : X.total w ≤ B) {c} (hYZ : X.Split P c Y Z) {T} (hT : 0 ≤ T) :
    S.area (S.rect (Y.band.profile w) T ⊓ S.rect (Z.band.profile w) T) ≤
      Nat.card G * mass w Y.band * Z.total w * c * exp X.r
  sits_inside {w} (hw : 0 ≤ w) {X : Stack G} (hX : X.Valid P W.span)
      (fit : X.total w ≤ B) {T} (room : X.alt P w X.r ≤ T) :
    S.rect (X.band.profile w) 0 ≤ S.critical P w X ∧
    S.critical P w X ≤ S.rect (X.band.profile w) T
  shift_equal {w u} (hw : 0 ≤ w) (hu : 0 ≤ u)
      {X Y : Stack G} (hX : X.Valid P W.span) (hY : Y.Valid P W.span)
      (shift : X.Shift P 0 Y) (hwu : X.total w = Y.total u) (fit : X.total w ≤ B) :
    S.critical P w X = S.critical P u Y
  split {w} (hw : 0 ≤ w) {X Y Z : Stack G} (hX : X.Valid P W.span)
      (fit : X.total w ≤ B) (hYZ : X.Split P (P.L / P.e) Y Z)
      {T} (room : X.alt P w X.r ≤ T) :
    (S.critical P w X ⊔ S.rect (Y.band.profile w) T) ⊓
      (S.critical P w X ⊔ S.rect (Z.band.profile w) T) = S.critical P w X
  sandwich {w} (hw : 0 ≤ w) {X : Stack G} (hX : X.Valid P W.span)
      (fit : X.total w ≤ B) {T} (room : X.alt P w X.r ≤ T)
      {s} (hs : s ∈ Set.Icc 0 1) :
    S.rect (X.band.profile (s*w)) ((1-s) * X.alt P w X.l) ≤ S.critical P w X ∧
    S.critical P w X ≤
      S.rect (X.band.profile (s*w)) T ⊔ S.cap ((1-s) * X.alt P w X.r)
  forward (ord : v ∈ W.ordinary)
      {w u J K} (hw : 0 ≤ w) (hwu : w ≤ u) (fit : u ≤ B)
      (hJ : W.Short J) (hK : W.Short K) (hp : W.Pair v J K)
      {T} (hT : 0 ≤ T) (depth : T ≤ (u - w) * (exp K.left * W.L v)) :
    S.rect (J.profile w) T ≤ S.rect (K.profile u) T
  reverse (ord : v ∈ W.ordinary)
      {w u u' J K} (hu' : 0 ≤ u') (hu : u' ≤ u) (hw : u - u' ≤ w)
      (fit : w + u' ≤ B) (hJ : W.Short J) (hK : W.Short K) (hp : W.Pair v J K)
      {s T} (hs : 0 ≤ s) (hsT : s ≤ T)
      (depth : s ≤ (w - (u - u')) * (exp K.left * W.L v))
      (room : (w + u') * (exp K.right * W.L v) ≤ T) :
    S.rect (K.profile u) s ≤ S.rect (J.profile w) T ⊔ S.rect (K.profile u') T

end Skin

universe u

def PatchThm : Prop :=
  ∀ {K F : GField} (r : Request K F) (v : r.V)
    {R : Type u} [Lattice R] [Ranked R] (S : Skin K.G R) {B : ℝ},
      S.Good (r.place v).phaseData B →
      S.Laws r.world v (r.place v).phaseData B

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
