module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts
public import OAI.NumberTheory.Transcendence.Geo.Ncf.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global

/-! # Base changes of the measuring line -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace AlgebraicGeometry.Sp

universe u

lemma isPullback_polynomial {R R' : Type u} [CommRing R] [CommRing R'] (f : R →+* R') :
    IsPullback (map (mapRingHom f)) (map C) (map C) (map f) := by
  refine .mk' ?_ ?_ ?_
  · rw [← map_comp, ← map_comp]
    congr 1
    ext; simp
  · intro T a b h h'
    apply adj.injective
    ext x
    · simpa using RingHom.congr_fun (congrArg adj h') x
    · simpa using RingHom.congr_fun (congrArg adj h) X
  · intro T a b h
    refine ⟨adj.symm (eval₂RingHom (adj b) (adj a X)), adj.injective ?_, adj.injective ?_⟩
    · ext x
      · simpa using RingHom.congr_fun (congrArg adj h.symm) x
      · simp
    · ext; simp

end AlgebraicGeometry.Sp

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'}
variable {S S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R'} {j : S' ⟶ S}
variable {D : S.IdealSheafData}

namespace MeasuringChart

lemma Cast.isPullback {D' : S'.IdealSheafData}
    {c : MeasuringChart s D} {c' : MeasuringChart s' D'}
    (h : c'.Cast f j c) (sq : IsPullback j s' s (Sp.map f)) :
    IsPullback (Sp.map (mapRingHom f)) c'.inc c.inc j := by
  refine .of_bot ?_ h.over sq
  rw [c.over, c'.over]
  exact Sp.isPullback_polynomial f

variable (c : MeasuringChart s D)

def baseChange (sq : IsPullback j s' s (Sp.map f)) : MeasuringChart s' (D.comap j) where
  inc := sq.lift (Sp.map (mapRingHom f) ≫ c.inc) (Sp.map C)
    (by rw [Category.assoc, c.over]; exact (Sp.isPullback_polynomial f).w)
  d := c.d.map f
  over := sq.lift_snd ..
  openImm := by
    suffices IsPullback (Sp.map (mapRingHom f)) _ c.inc j from
      MorphismProperty.of_isPullback this inferInstance
    refine .of_bot ?_ (sq.lift_fst ..).symm sq
    rw [sq.lift_snd, c.over]
    exact Sp.isPullback_polynomial f
  divisor := by
    rw [← Scheme.IdealSheafData.comap_comp, sq.lift_fst, Scheme.IdealSheafData.comap_comp,
      c.divisor, Sp.comap_ideal, Ideal.map_span, Set.image_singleton]; rfl
  coeff_zero := by rw [coeff_map, c.coeff_zero, map_zero]
  coeff_one := by rw [coeff_map, c.coeff_one, map_one]
  sep := c.sep.map
  leading := by
    cases subsingleton_or_nontrivial R'
    · rw [Subsingleton.elim (c.d.map f).leadingCoeff 1]
      exact isUnit_one
    · rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (c.leading.map f).ne_zero]
      exact c.leading.map f

lemma cast_baseChange (sq : IsPullback j s' s (Sp.map f)) :
    (c.baseChange sq).Cast f j c :=
  ⟨rfl, (sq.lift_fst ..).symm⟩

end MeasuringChart

namespace LineGeometry

variable (L : LineGeometry R) (f : R →+* R')

def baseChange :
    LineGeometry R' where
  S := pullback L.s (Sp.map f)
  s := pullback.snd _ _
  D := L.D.comap (pullback.fst _ _)
  aff := L.aff.baseChange (IsPullback.of_hasPullback ..)
  inv := L.inv.baseChange (IsPullback.of_hasPullback ..)
  projective := IsProjective.of_isPullback (IsPullback.of_hasPullback ..) L.projective
  base := L.base.baseChange (IsPullback.of_hasPullback ..)
  transition g t := by
    let sq := IsPullback.of_hasPullback L.s (Sp.map f)
    change (L.aff.baseChange sq).place g t = (L.inv.baseChange sq).place g _
    apply sq.hom_ext
    · rw [(L.aff.cast_baseChange sq).place, (L.inv.cast_baseChange sq).place]
      exact L.transition _ t
    · simp

def cart :
    Cart f (L.baseChange f) L where
  hom := pullback.fst _ _
  pb := .of_hasPullback ..
  comap := rfl
  aff := L.aff.cast_baseChange _
  inv := L.inv.cast_baseChange _

end LineGeometry

namespace NcfLine

variable {J ι : Type} [SmallCategory J] [Fintype ι]
variable (C : NcfLine J ι R) (f : R →+* R')

def baseChange :
    NcfLine J ι R' where
  toLineGeometry := C.toLineGeometry.baseChange f
  F := SFT.baseChangeDiag C.F (pullback.fst C.s (Sp.map f))
  m := C.m
  V := NcfDiagram.comapV (SFT.cartNat ..) C.V
  ncf := C.ncf.baseChange (IsPullback.of_hasPullback ..) (SFT.cartNat ..)

def cart :
    Cart f (C.baseChange f) C where
  toCart := C.toLineGeometry.cart f
  cart := SFT.cartNat ..
  m_eq := rfl
  comapV _ _ := rfl

lemma ncf_chart (c : MeasuringChart C.s C.D) :
    NcfDiagram (Sp.map Polynomial.C) (Sp.ideal (Ideal.span {c.d})) C.m
      (C.chart c) (C.chartV c) := by
  rw [← c.over, ← c.divisor]
  exact C.ncf.restrict (C.chartCart c)

end NcfLine

end OAI.NumberTheory.Transcendence.MumfordTate.M
