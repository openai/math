module

import Mathlib.RingTheory.Flat.TorsionFree
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkChart
public import OAI.NumberTheory.Transcendence.Geo.Ncf.GM
public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec
import OAI.NumberTheory.Transcendence.Geo.Log.Spread
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Spreading markers

Construction for `MarkerSpread`. First spread geometry, then apply
spread for uniform cohomology in both charts, including basis
compatibility on a common field in the affine chart. This gives a
common model where we can compare beacon series by tying.
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
namespace MarkerSpread

open AlgebraicGeometry CategoryTheory Polynomial Filter LogFam

attribute [local irreducible] DR DMap.hcell

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

private lemma eventually_isUnit {d : ℤ} (hd : d ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsUnit (d : ℤ_[p.val]) :=
  (primes_eventually_isCoprime hd).mono fun _ hp =>
    PadicInt.isUnit_iff.mpr (PadicInt.norm_intCast_eq_one_iff.mpr hp)

section
variable {J ι : Type} [SmallCategory J] [Fintype ι] [NcfFacts]
variable {R : Type} [CommRing R] {f : R →+* ℚ}
variable {C : NcfLine J ι R} {C' : NcfLine J ι ℚ}
variable {c : MeasuringChart C.s C.D} {c' : MeasuringChart C'.s C'.D}
variable {W : Cell J} {i : ℤ} {I : Type}

private lemma uniform (C' : NcfLine J ι ℚ) (c' : MeasuringChart C'.s C'.D) (W : Cell J) :
    C'.UniformChart c' W :=
  (C'.ncf_chart c').uniform c'.sep W

variable [CohFacts]

/-- Spread a basis on one chart. -/
private lemma spread_chart (N : ℤ) (hN : N ≠ 0) [IsLocalization.Away N R]
    (a : C'.Cart f C) (h : c'.Cast f a.hom c) [Finite I]
    (e : Module.Basis I ℚ[X] (C'.chartH c' W i)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (g : R →+* ℤ_[p.val])
      (D : NcfLine J ι ℤ_[p.val]) (b : D.Cart g C)
      (d : MeasuringChart D.s D.D) (k : d.Cast g b.hom c),
      D.UniformChart d W ∧
        ∃ e' : Module.Basis I ℤ_[p.val][X] (D.chartH d W i),
        ∀ j, ∃ z : ℤ, z ≠ 0 ∧ ∃ x,
          a.chartPull h W i x = z • e j ∧ b.chartPull k W i x = z • e' j := by
  have := IsLocalization.isNoetherianRing (.powers N) R inferInstance
  let : IsIso (𝟙 (Sp R[X])) := IsIso.id _
  let : IsIso (𝟙 (Sp ℚ[X])) := IsIso.id _
  obtain ⟨n, hn, hnc⟩ := ((C.ncf_chart c).solid c.sep).spreadQ
    (F := C.chartLog c) (G := C'.chartLog c') (W := W) (i := i) (f := a.chartLog h)
    (𝟙 (Sp R[X])) (𝟙 (Sp ℚ[X])) N hN f (a.chartLog_isBC h) h.mapLog_square (uniform C' c' W) e
  filter_upwards [eventually_isUnit hn] with p hp g D b d k
  let : IsIso (𝟙 (Sp ℤ_[p.val][X])) := IsIso.id _
  have hz := @hnc ℤ_[p.val] inferInstance inferInstance inferInstance hp g
    d.baseLog (𝟙 (Sp ℤ_[p.val][X])) inferInstance (D.chartLog d)
    ((D.ncf_chart d).solid d.sep) k.mapLog (b.chartLog k) (b.chartLog_isBC k) k.mapLog_square
  exact hz

/- Compatibility in the common chart. -/
omit [CohFacts] [NcfFacts] in
private lemma agrees {p : Nat.Primes} {g : R →+* ℤ_[p.val]}
    {D : NcfLine J ι ℤ_[p.val]} {E : NcfLine J ι ℚ_[p.val]}
    (a : C'.Cart f C) (b : D.Cart g C)
    {u : R →+* ℚ_[p.val]} (c : E.Cart u C)
    (ua : (algebraMap ℚ ℚ_[p.val]).comp f = u)
    (ub : (algebraMap ℤ_[p.val] ℚ_[p.val]).comp g = u)
    {xa : C'.chartH C'.aff W i} {xb : D.chartH D.aff W i}
    (h : ∃ z : ℤ, z ≠ 0 ∧ ∃ x, a.chartPull a.aff W i x = z • xa ∧
      b.chartPull b.aff W i x = z • xb) :
    let v := c.factor a _ ua
    let w := c.factor b _ ub
    w.chartPull w.aff W i xb = v.chartPull v.aff W i xa := by
  obtain ⟨z,hz,x,r,s⟩ := h
  have hu : IsUnit (z : ℚ_[p.val][X]) := by
    rw [← map_intCast (Polynomial.C : ℚ_[p.val] →+* _)]
    exact (Int.cast_ne_zero.mpr hz).isUnit.map _
  intro v w
  rw [← sub_eq_zero, ← hu.smul_eq_zero, smul_sub, sub_eq_zero]
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      ← map_zsmul, ← map_zsmul, ← r, ← s]
  exact (NcfLine.Cart.chartPull_factor b c _ ub b.aff w.aff c.aff W i x).trans
    (NcfLine.Cart.chartPull_factor a c _ ua a.aff v.aff c.aff W i x).symm

variable [CenterExcision]

omit [CohFacts] in
private lemma exists_modelℓ {S : Stage} [Fintype I] (e : S.C.AffBasis S.r I)
    (p : Nat.Primes)
    {D : NcfLine S.J S.ι ℤ_[p.val]} (b : D.Beacon S.r)
    (ua : D.UniformChart D.aff S.markCell) (ui : D.UniformChart D.inv S.markCell)
    (e' : D.AffBasis S.r I)
    {E : NcfLine S.J S.ι ℚ_[p.val]}
    (v : E.Cart (algebraMap ℚ ℚ_[p.val]) S.C)
    (w : E.Cart (algebraMap ℤ_[p.val] ℚ_[p.val]) D)
    (hb : w.beacon b = v.beacon S.beacon)
    (he : ∀ j, w.chartPull w.aff S.markCell S.r (e' j) =
      v.chartPull v.aff S.markCell S.r (e j)) :
    Nonempty (S.Modelℓ p.val e) := by
  obtain ⟨t⟩ := ua.stencil b e'
  refine ⟨⟨D, ua, ui, E, w, v, e', he, D.series b e', fun i => ?_, t⟩⟩
  obtain ⟨e'',he''⟩ := ua.exists_cart_basis w w.aff e'
  let h := fun j => (he j).symm.trans (he'' j)
  rw [← ua.cart_series w b he'' i, hb]
  exact (uniform S.C S.C.aff S.markCell).cart_series v S.beacon h i

end

theorem assemblyStep [NcfFacts] [CohFacts] [CenterExcision] [BeaconSpread] :
    MarkerSpread := by
  constructor
  intro S I _ e
  obtain ⟨N, hN, R, _, _, f, C, b₀, a, ha⟩ := BeaconSpread.spread S.C S.beacon
  obtain ⟨n, ⟨k⟩⟩ := (uniform S.C S.C.inv S.markCell).exists_fin_basis S.r
  filter_upwards [spread_chart N hN a a.aff e, spread_chart N hN a a.inv k,
    eventually_isUnit hN] with p h₁ h₂ hp
  let g : R →+* ℤ_[p.val] := IsLocalization.Away.lift N (show IsUnit ((Int.castRingHom _) N) from hp)
  let D := C.baseChange g
  let b := C.cart g
  obtain ⟨ua,e',he⟩ := h₁ g D b D.aff b.aff
  obtain ⟨ui,_⟩ := h₂ g D b D.inv b.inv
  let u := (algebraMap ℚ ℚ_[p.val]).comp f
  let c := C.cart u
  have ub : (algebraMap ℤ_[p.val] ℚ_[p.val]).comp g = u :=
    IsLocalization.ringHom_ext (.powers N) (Subsingleton.elim _ _)
  refine exists_modelℓ e p (b.beacon b₀) ua ui e'
    (c.factor a _ rfl) (c.factor b _ ub) ?_ (fun j => agrees a b c rfl ub (he j))
  rw [← ha, NcfLine.Cart.beacon_factor, NcfLine.Cart.beacon_factor]

end MarkerSpread
end OAI.NumberTheory.Transcendence.MumfordTate.M
