module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.CrystalFrobenius
public import OAI.NumberTheory.Transcendence.Deep.Frob.Compat
import OAI.NumberTheory.Transcendence.Deep.Frob.View
import OAI.NumberTheory.Transcendence.Geo.Log.SpDivisors
import OAI.NumberTheory.Transcendence.Deep.Frob.Ncf

/-!
# Relative Frobenius matrix

We apply crystalline operations to the two-chart measuring families.

This is the assembly step producing `MumfordTate.M.FrobeniusBridge`:
the relative slope-controlled Frobenius matrix for a measuring
stage, given absolute crystalline compatibility of a comparison.

* Spread a measuring stage (through `MarkerSpread`).
* Verify log coordinates, overlap and marking conditions.
* Apply `View`, getting cusp identity.
* At a Teichmüller point, take finite unramified coefficients
  and a Frobenius-stable model of the family specialized at
  that point (i.e., the coefficient ring has a Frobenius lift;
  no Frobenius lift on the scheme is needed).
* The view computes this model's absolute crystalline Frobenius
  matrix at all finite levels, hence also integrally.
* By absolute compatibility, this gives the rational
  specialization formula on the comparison matrix.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deep Deep.Crys LogFam LogSch
open scoped Polynomial PowerSeries

attribute [local irreducible] DiffSpace.derived space Map.space spaceScalar drScalar DR DMap.hcell

namespace MumfordTate.M

open Module (Basis)
variable {I : Type}

namespace NcfLine

variable {J ι : Type} [SmallCategory J] [Fintype ι]
variable {R S : Type} [CommRing R] [CommRing S]
variable (C : NcfLine J ι R) (c : MeasuringChart C.s C.D)
variable {A : Cell J} {i : ℤ}

def branch : Branch c.baseLog c.d where
  chart := spChart (fun _ => c.d)
  affine := spChart_isAffine _ (C.ncf_chart c).shape.base.snc

lemma branch_geom : (C.branch c).chart.geom = 𝟙 (Sp R[X]) :=
  spChart_geom _

lemma branch_ordinary (v : R[X] →+* S) (h : IsUnit (v c.d)) :
    ((C.branch c).ordinary v h).hom = Sp.map v := by
  rw [← (C.branch c).geom_ordinary v h, branch_geom]
  exact (Category.comp_id _).symm

@[implicit_reducible]
def frame (h : C.UniformChart c A) (b : Basis I R[X] (C.chartH c A i)) :
    PFrame R A i I where
  d := c.d
  zero := c.coeff_zero
  one := c.coeff_one
  T := c.baseLog
  b := C.branch c
  F := C.chartLog c
  good := (C.ncf_chart c).hasCoord
  v := b
  frame := h.isFrame b

open Polynomial (eval₂RingHom)

lemma overlap (g : R →+* S) (x y : S) (h : x * y = 1)
    (hy : IsUnit (eval₂RingHom g y C.inv.d)) :
    ∃ hx : IsUnit (eval₂RingHom g x C.aff.d),
      ((C.branch C.aff).ordinary _ hx).hom ≫ C.aff.inc =
      ((C.branch C.inv).ordinary _ hy).hom ≫ C.inv.inc := by
  have e : C.aff.place g x = C.inv.place g y :=
    C.transition g ⟨x, y, h, (mul_comm ..).trans h⟩
  have hx : IsUnit (C.aff.d.eval₂ g x) := by
    rw [← Ideal.span_singleton_eq_top, ← Sp.ideal_injective.eq_iff,
      ← MeasuringChart.comap_place, e, MeasuringChart.comap_place, Sp.ideal_injective.eq_iff]
    exact Ideal.span_singleton_eq_top.mpr hy
  refine ⟨hx, ?_⟩
  have hu : IsUnit ((eval₂RingHom g x) C.aff.d) := hx
  have ha := branch_ordinary C C.aff (eval₂RingHom g x) hu
  have hb := branch_ordinary C C.inv (eval₂RingHom g y) hy
  exact (congrArg (fun f : Sp S ⟶ Sp R[X] => f ≫ C.aff.inc) ha).trans
    (e.trans (congrArg (fun f : Sp S ⟶ Sp R[X] => f ≫ C.inv.inc) hb).symm)

def link {K : Type} (h : C.UniformChart C.aff A) (h' : C.UniformChart C.inv A)
    (b : Basis I R[X] (C.chartH C.aff A i)) (b' : Basis K R[X] (C.chartH C.inv A i)) :
    Link (C.frame C.aff h b) (C.frame C.inv h' b') where
  T := C.baseLog
  F := C.log
  r := C.aff.incLog
  s := C.inv.incLog
  pos := C.chartCartLog _
  neg := C.chartCartLog _
  pos_bc := C.chartCartLog_isBC _
  neg_bc := C.chartCartLog_isBC _
  overlap := C.overlap

open PowerSeries (trunc)

lemma eval_trunc {g : R⟦X⟧ →+* S} {n : ℕ} (hn : g PowerSeries.X ^ n = 0)
    (z : R⟦X⟧) :
    eval₂RingHom (g.comp PowerSeries.C) (g PowerSeries.X) (trunc n z) = g z := by
  have : PowerSeries.X ^ n ∣ (trunc n z : R⟦X⟧) - z :=
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by simp [PowerSeries.coeff_trunc, hm]
  rw [Polynomial.coe_eval₂RingHom, ← Polynomial.hom_eval₂,
    Polynomial.eval₂_C_X_eq_coe]
  simpa [hn, sub_eq_zero] using map_dvd g this

lemma tells [Fintype I] (h : C.UniformChart c A)
    (b : Basis I R[X] (C.chartH c A i)) {v : I → R⟦X⟧}
    (d : Stencil (C.chartLog c) (𝟙 (Sp R[X])) b v) :
    (C.frame c h b).Tells v := by
  refine ⟨⟨d.U, d.g, d.closed.cancel, d.z⟩, ?_⟩
  rintro S _ g ⟨n, hn⟩
  rw [scalars_eq]
  intro D l _
  let f := eval₂RingHom (g.comp PowerSeries.C) (g PowerSeries.X)
  have e := (C.branch c).geom_eval f
  rw [branch_geom] at e
  obtain ⟨a, ha, t⟩ := d.read l (𝟙 (Sp S)) f (e.trans (Category.id_comp _).symm)
    (n := n) (by simpa [f] using hn)
  simp only [f, eval_trunc hn] at t
  exact ⟨a, ha, t⟩

end NcfLine
end MumfordTate.M

/-! ### Absolute formula at a point -/
namespace Deep.Crys.View

open MumfordTate MumfordTate.F
open Polynomial (eval₂RingHom)

variable {R S : Type} [CommRing R] [CommRing S]
variable {J : Type} [SmallCategory J] {A : Cell J} {i : ℤ}
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
variable {a : PFrame R A i I} {B : L.Base}

lemma point_columns (v : View B p a) (k : SlopeKit B p)
    (x : Integers p) (hx : B.Ordinary x)
    (f : R →+* S) (y : S) {r : Power p S}
    (rf : r.φ.comp f = f) (ry : r.φ y = y ^ p)
    (s : S →+* Integers p) (sf : s.comp f = v.ρ) (sy : s y = x)
    {t : units (Sp S) ⟶ a.T}
    (e : t.hom ≫ a.b.chart.geom = Sp.map (eval₂RingHom f y))
    {D : J ⥤ SchFT S} {z : DMap (Fam D) a.F t} (hz : z.IsBC)
    (ψ : AbsPhi v.o r D A i)
    {M : Matrix I I S} (hc : Columns (z.spec a.v) (ψ.φ ∘ z.spec a.v) M) :
    M.map s = v.point k x hx := by
  refine Matrix.ext fun j l => ModPower.ext p fun n => ?_
  let q := ModPower.mk (R := S) p n
  let g := ModPower.mk (R := Integers p) p n
  let σ := ModPower.map p n s
  let c := SFT.cartNat D (Sp.map q)
  let z' := z.comp c.units
  have spec (m) : z'.spec a.v m = c.units.hcell A i (z.spec a.v m) := by
    rw [DMap.spec]
    unfold z'
    rw [DMap.hcell_comp]
    rfl
  have e' : (unitsMap (Sp.map q) ≫ t).hom ≫ a.b.chart.geom =
      Sp.map q ≫ Sp.map (eval₂RingHom f y) :=
    (Category.assoc _ _ _).trans (congrArg (Sp.map q ≫ ·) e)
  suffices (M.map q).map σ = (v.point k x hx).map g by
    exact congrArg (fun Z => Z j l) this
  have lift (z : S) :
      Sp.map σ ≫ Sp.map q ≫ Sp.map (eval₂RingHom f z) =
        Sp.map (eval₂RingHom (g.comp v.ρ) (g (s z))) := by
    rw [← Category.assoc, ← Sp.map_comp, show σ.comp q = g.comp s from rfl,
      ← Sp.map_comp, RingHom.comp_assoc, map_eval₂ s sf rfl, map_eval₂ g rfl rfl]
  refine v.columns k x hx g (r.pad n) σ ?_ ?_ (hz.comp c.isBC_units) ?_
  · rw [e', lift, sy]
  · have comm : Sp.map (r.pad n).φ ≫ Sp.map q = Sp.map q ≫ Sp.map r.φ :=
      (Sp.map_comp ..).symm.trans (Sp.map_comp q r.φ)
    rw [e', ← Category.assoc (Sp.map (r.pad n).φ), comm, Category.assoc,
      ← Sp.map_comp r.φ, map_eval₂ _ rf ry, lift, map_pow, map_pow, sy]
  · refine hc.map q _ (hcell_smul c.units) (fun m => (spec m).symm) fun m => ?_
    rw [spec]
    exact ψ.reduce _ rfl c.units _ _

open Arith.Local

/-- Comparison formula from a good complete model for the point. -/
lemma point_pp (v : View B p a) (k : SlopeKit B p)
    (x : Integers p) (hx : B.Ordinary x)
    (f : R →+* S) (y : S) {r : Power p S}
    (rf : r.φ.comp f = f) (ry : r.φ y = y ^ p)
    (s : S →+* Integers p) (sf : s.comp f = v.ρ) (sy : s y = x)
    {t : units (Sp S) ⟶ a.T}
    (e : t.hom ≫ a.b.chart.geom = Sp.map (eval₂RingHom f y))
    {D : J ⥤ SchFT S} {z : DMap (Fam D) a.F t} (hz : z.IsBC)
    (h : Good D) (c : Complete p D)
    {σ : S →+* Qpbar p} (l : PP.Lands r σ)
    (sq : (algebraMap _ ℂ_[p]).comp σ = (algebraMap _ ℂ_[p]).comp s)
    {X : Cell (SchFT (Qpbar p))}
    (g : Cell.Along X (A.map D) (Sp.map σ)) (d : I → X.HD i)
    (hd : ∀ j, X.fromN i (g.pullN i ((A.mapN D i).symm (z.spec a.v j))) = d j)
    {pp : PP} [pp.Scalar] (hi : pp.Integral v.o) :
    ∃ G : Matrix I I (Qpbar p),
      G.map (algebraMap _ ℂ_[p]) = (v.point k x hx).map (algebraMap _ _) ∧
      ∀ b : Module.Basis I ℚ_[p] (X.ET p i), pp.FrobMatrix d b G := by
  let ψ := c.phi v.o r h.coord A i
  obtain ⟨M, hM⟩ := IsFrame.exists_columns a.frame .refl hz (ψ.φ ∘ z.spec a.v)
  refine ⟨M.map σ, ?_, fun b => pp.frobMatrix _ _ (fun j => ?_) _⟩
  · rw [← v.point_columns k x hx f y rf ry s sf sy e hz ψ hM]
    exact Matrix.ext fun _ _ => DFunLike.congr_fun sq _
  · have H := hi l h ψ g ((A.mapN D i).symm (z.spec a.v j))
    rw [ψ.φN_symm] at H
    have hj : ψ.φ (z.spec a.v j) = ∑ n, M n j • z.spec a.v n := hM j
    rw [hj, map_sum, map_sum, map_sum] at H
    simp only [map_smul, LinearMap.map_smulₛₗ, hd] at H
    exact H

end Deep.Crys.View

namespace MumfordTate.M.Stage.Modelℓ

open Arith.Local F
open Module (Basis)

variable {S : Stage} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    {e : S.C.AffBasis S.r I}
    (m : S.Modelℓ p e)

lemma d_eq : m.int.aff.d = S.base.dOver ℤ_[p] := by
  apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p]) (FaithfulSMul.algebraMap_injective ..)
  have h : S.base.dOver ℚ = S.C.aff.d := S.base.dOver_rat
  rw [m.cast.aff.d_map, ← m.base.aff.d_map, ← h, L.Base.map_dOver, L.Base.map_dOver]

abbrev frame : PFrame ℤ_[p] S.markCell S.r I :=
  m.int.frame m.int.aff m.aff m.basis

def view (o : Op) (hp : 2 < p) : View S.base p m.frame :=
  View.ofZp o hp (RingHom.id _) m.d_eq

lemma cusp_eq (o : Op) (hp : 2 < p) :
    cuspIntegral p ∘ PowerSeries.map (m.view o hp).ρ ∘ m.v =
      cuspCp p ∘ S.series e := by
  funext j
  simp only [Function.comp_apply, cuspIntegral, cuspCp, RingHom.comp_apply]
  congr 1
  change PowerSeries.map _ (PowerSeries.map (algebraMap _ _) (m.v j)) = _
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] ℂ_[p],
    PowerSeries.map_comp, RingHom.comp_apply, m.map_v,
    ← RingHom.comp_apply, ← PowerSeries.map_comp, ← IsScalarTower.algebraMap_eq]

attribute [local irreducible] NcfLine.meet

section
open Polynomial

variable {R : Type} [CommRing R]

/-- Agreement at a specialization over Qpbar. -/
lemma specialize_eq
    (σ : R →+* Qpbar p) (f : ℤ_[p] →+* R) (hf : σ.comp f = algebraMap _ _)
    (x : Qpbar p) (hx : S.On x) (y : R) (hy : σ y = x)
    {D : S.J ⥤ SchFT R}
    (a : SFT.CartNat (Sp.map (eval₂RingHom f y)) D (m.int.chart m.int.aff))
    (u : IsUnit (eval₂RingHom f y m.int.aff.d)) :
    ∃ g : Cell.Along (S.atPt x) (S.markCell.map D) (Sp.map σ), ∀ j,
      (S.atPt x).fromN _ (g.pullN _ (m.int.meet _ a u _ _ (m.basis j))) =
        S.specialize x hx (e j) := by
  let a₀ := S.ptChartCart (S.at_aff x)
  have u₀ := (S.at_aff x).isUnit hx
  let q := eval₂RingHom (algebraMap ℚ_[p] (Qpbar p)) x
  have q₀ : q.comp (mapRingHom (algebraMap ℚ ℚ_[p])) = evaluate x :=
    RingHom.ext fun z => by
      change (z.map _).eval₂ _ x = z.eval₂ _ x
      rw [eval₂_map, ← IsScalarTower.algebraMap_eq]
  let a₁ := a₀.factor (m.base.chart m.base.aff) (Sp.map q)
    (by rw [← Sp.map_comp, q₀])
  have u₁ : IsUnit (q m.rat.aff.d) := by
    rw [← m.base.aff.d_map]
    exact (DFunLike.congr_fun q₀ S.C.aff.d).symm ▸ (show IsUnit (evaluate x S.C.aff.d) from u₀)
  have q₂ : q.comp (mapRingHom (algebraMap ℤ_[p] ℚ_[p])) = σ.comp (eval₂RingHom f y) := by
    rw [map_eval₂ σ hf hy]
    exact RingHom.ext fun z => by
      change (z.map _).eval₂ _ x = z.eval₂ _ x
      rw [eval₂_map, ← IsScalarTower.algebraMap_eq]
  let a₂ := (a₁.comp (m.cast.chart m.cast.aff)).cast ((Sp.map_comp ..).symm.trans (congrArg Sp.map q₂))
  have u₂ : IsUnit ((σ.comp (eval₂RingHom f y)) m.int.aff.d) := u.map σ
  let c := a₂.factor a (Sp.map σ) (Sp.map_comp ..).symm
  refine ⟨S.markCell.cartAlong c, fun j => ?_⟩
  refine congrArg ((S.atPt x).fromN S.r) ?_
  rw [m.int.pullN_meet _ a u a₂ u₂ c (a₂.factor_hom _ _ _),
    ← m.cast.meet_chartPull m.cast.aff a₂ u₂ a₁ u₁ (fun _ => rfl),
    m.agrees, m.base.meet_chartPull m.base.aff a₀ u₀ a₁ u₁ (a₀.factor_hom _ _ _)]

variable {pp : PP} [pp.Scalar] {o : Op} (hi : pp.Integral o)
variable (hp : 2 < p) (k : SlopeKit S.base p)

def AtPoint (m : S.Modelℓ p e) (pp : PP) (o : Op) (hp : 2 < p)
    (k : SlopeKit S.base p) (a : Integers p) (ha : S.base.Ordinary a)
    (x : Qpbar p) (hx : S.On x) : Prop :=
  ∃ G : Matrix I I (Qpbar p),
    G.map (algebraMap _ ℂ_[p]) = ((m.view o hp).point k a ha).map (algebraMap _ _) ∧
    ∀ b : Basis I ℚ_[p] ((S.atPt x).ET p S.r),
      pp.FrobMatrix (fun j => S.specialize x hx (e j)) b G

include hi
lemma atPoint_of [AdicSpec] (a : Integers p) (ha : S.base.Ordinary a)
    (x : Qpbar p) (hx : S.On x)
    [IsNoetherianRing R] [IsDomain R] [CharZero R] [IsAdicComplete (powerIdeal p R) R]
    {r : Power p R}
    (f : ℤ_[p] →+* R) (y : R)
    (rf : r.φ.comp f = f) (ry : r.φ y = y ^ p)
    (s : R →+* Integers p) [IsLocalHom s] (sf : s.comp f = algebraMap _ _) (sy : s y = a)
    (σ : R →+* Qpbar p) (l : PP.Lands r σ) (hf : σ.comp f = algebraMap _ _)
    (hy : σ y = x)
    (sq : (algebraMap _ ℂ_[p]).comp σ = (algebraMap _ ℂ_[p]).comp s) :
    m.AtPoint pp o hp k a ha x hx := by
  have u : IsUnit (eval₂RingHom f y m.int.aff.d) := by
    rw [← isUnit_map_iff s, ← RingHom.comp_apply, map_eval₂ s sf sy,
      coe_eval₂RingHom, eval₂_eq_eval_map, m.d_eq, L.Base.map_dOver]
    exact ha
  let c := (m.int.fiberCart f y).factor (m.int.chartCart m.int.aff)
    (Sp.map (eval₂RingHom f y)) rfl
  have h : Good (m.int.fiber f y) := ⟨m.int.smooth_fiber f y u, m.int.projective_fiber f y⟩
  obtain ⟨g, hg⟩ := m.specialize_eq σ f hf x hx y hy c u
  let z := m.int.meetLog _ c u
  have hz : z.IsBC := (m.int.ncf_chart m.int.aff).logOrd_isBC c _
  refine (m.view o hp).point_pp k a ha f y rf ry s sf sy ?_ hz h
    (AdicSpec.complete p h) l sq g _ (fun j => ?_) hi
  · change Sp.map _ ≫ (m.int.branch m.int.aff).chart.geom = _
    rw [NcfLine.branch_geom]
    exact Category.comp_id _
  · rw [← hg j, ← LinearEquiv.symm_apply_apply (S.markCell.mapN _ _) (m.int.meet _ c u _ _ _),
      m.int.mapN_meet]
    rfl

end

lemma power_unram
    {E : IntermediateField ℚ_[p] (Qpbar p)} (h : E ≤ unram p) [IsGalois ℚ_[p] E]
    {g : GQp p} (hg : IsGeoFrob g p) :
    ∃ r : Power p (integers E), PP.Lands r (algebraMap _ (Qpbar p)) ∧
      ∀ y, r.φ y = g⁻¹ • y := by
  let t : integers E →+* integers (unram p) :=
    ((IntermediateField.inclusion h).toRingHom.comp (algebraMap _ _)).codRestrict
      _ fun x => mem_integers.mpr (mem_integers.mp x.2)
  let s : Power p (integers (unram p)) := {
    φ := MulSemiringAction.toRingHom (GQp p) _ g⁻¹
    modp := hg.dvd_unram }
  let r : Power p (integers E) := {
    φ := MulSemiringAction.toRingHom (GQp p) _ g⁻¹
    modp x := by
      have h := dvd_iff_norm_le.mp (s.modp (t x))
      exact dvd_iff_norm_le.mpr h }
  exact ⟨r, ⟨t, s, rfl, rfl⟩, fun _ => rfl⟩

variable {pp : PP} [pp.Scalar] {o : Op} (hi : pp.Integral o)
variable (hp : 2 < p) (k : SlopeKit S.base p) [AdicSpec]

include hi

open IntermediateField

lemma atPoint_teich (a : Integers p) (ht : IsTeich a) (ha : S.base.Ordinary a)
    (x : Qpbar p) (hx : S.On x) (he : algebraMap _ ℂ_[p] x = a) :
    m.AtPoint pp o hp k a ha x hx := by
  obtain ⟨n, hn, hn'⟩ := ht
  have hnp : ¬ p ∣ n := (Fact.out : p.Prime).coprime_iff_not_dvd.mp hn
  have xpow : x ^ n = 1 := by
    apply (algebraMap _ ℂ_[p]).injective
    rw [map_pow, he, map_one]
    exact congrArg Subtype.val hn'
  have norm_x : ‖x‖ ≤ 1 := by
    rw [← norm_algebraMap' ℂ_[p], he]
    exact mem_integers.mp a.2
  let E := ℚ_[p]⟮x⟯
  have eu : E ≤ unram p := adjoin_simple_le_iff.mpr (root_mem_unram hnp xpow)
  have : IsGalois ℚ_[p] E := isGalois_of_le_unram eu
  have : FiniteDimensional ℚ_[p] E :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  obtain ⟨g, hg⟩ := exists_geoFrob p
  obtain ⟨r, hr, eq⟩ := power_unram eu hg
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self ℚ_[p] x⟩, mem_integers.mpr norm_x⟩
  refine m.atPoint_of hi hp k a ha x hx (algebraMap _ _) y ?_ ?_
    (algebraMap _ _) ?_ ?_ _ hr ?_ ?_ ?_
  · exact RingHom.ext fun z => (eq _).trans (smul_algebraMap g⁻¹ z)
  · rw [eq]
    exact Subtype.ext (Subtype.ext (hg.root hnp xpow))
  · exact (IsScalarTower.algebraMap_eq ..).symm
  · exact Subtype.ext he
  · exact (IsScalarTower.algebraMap_eq ..).symm
  · rfl
  · rfl

include m hp

lemma exists_isFrob : ∃ G, S.IsFrob pp e k G := by
  obtain ⟨n, ⟨b⟩⟩ := m.inv.exists_fin_basis S.r
  let c := m.int.link m.aff m.inv m.basis b
  refine ⟨(m.view o hp).slope k c, ?_, ?_⟩
  · exact (m.view o hp).slope_cusp k c _
      (m.int.tells _ m.aff _ m.stencil) _ (m.cusp_eq o hp)
  · intro a ht ha x hx he d
    obtain ⟨G, hG, f⟩ := m.atPoint_teich hi hp k a ht ha x hx he
    exact ⟨G, hG.trans ((m.view o hp).point_slope k c a ha).symm, f d⟩

end MumfordTate.M.Stage.Modelℓ

namespace MumfordTate.M

open Filter

@[expose] public def FrobeniusBridge : Prop :=
  ∀ pp : PP, pp.Scalar → pp.Crystalline → FrobeniusMatrix pp

public lemma assemblyStep_relativeFrob [MarkerSpread] [AdicSpec] :
    FrobeniusBridge := by
  rintro pp _ ⟨o, ho⟩ S I _ e
  have t : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [MarkerSpread.model S e, t.eventually (eventually_gt_atTop 2)]
    with p hm hp
  let : Fact (Nat.Prime p) := ⟨p.2⟩
  obtain ⟨m⟩ := hm
  exact fun k => m.exists_isFrob ho.integral hp k

end MumfordTate.M
end OAI.NumberTheory.Transcendence
