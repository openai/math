module

public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkTie
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkCenter
import OAI.NumberTheory.Transcendence.Geo.TopSite.ProperExcision
import OAI.NumberTheory.Transcendence.Geo.Katz.CellCx
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Closed center

For marking on a center which is a diagram of closed subspaces of
topological spaces, the centered condition follows from acyclicity
of the scalar fiber off the center, stalkwise. In particular apply
to (log) de Rham coefficients where the scalar section is a unit
off the center.

We will thus get series vectors for beacons on diagrams whose
logarithmic de Rham cohomology is finite free in the relevant degrees.
-/

@[expose] public section
noncomputable section
open CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence

/-- Given by a closed embedding of topological spaces. -/
inductive Geom.IsClosedSubspace :
    {S T : Site.{0}} → Geom S T → Prop
  | mk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {g : Geom (TopSite X) (TopSite Y)} (h : IsClosedEmbedding g) : g.IsClosedSubspace

private lemma Geom.IsClosedSubspace.cart {S T : Site.{0}} {g : Geom S T} (h : g.IsClosedSubspace)
    {A : CxSh T} {B : CxSh T} (ha : A.BoundedBelow) (hb : B.BoundedBelow)
    (u : A.Hom B) (hu : ∀ x ∉ Set.range g, (u.app x).Qiso) :
    Cx.IsCart (g.pullCxArrow A).rg u.rg (g.pullCxHom u).rg (g.pullCxArrow B).rg := by
  cases h with
  | mk h => exact Geom.closed_excision _ h ha hb u hu

variable {J : Type*} [Category* J]
variable {S T : Sites J} {R : Type*} [CommRing R]

def Sites.Map.IsClosedSubspace (g : S.Map T) : Prop :=
  ∀ j, (g.app j).IsClosedSubspace

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
variable {g : T.Map S} {t : R}

theorem MumfordTate.M.Centered.of_closed {A : Coeffs S} [A.Scalar R]
    (hg : g.IsClosedSubspace)
    (hb : ∀ j, (A.obj j).BoundedBelow)
    (ht : ∀ j, ∀ p ∉ Set.range (g.app j), (((A.obj j).stalk p).smulMap t).Qiso)
    (W : Cell J) :
    MumfordTate.M.Centered g A t W := by
  have sq : Cx.IsCart ((g.pullArrow A).cellCx W)
      ((A.smulMap t).cellCx W) (((g.pullCoeffs A).smulMap t).cellCx W)
      ((g.pullArrow A).cellCx W) := by
    apply W.isCart_cohNat
    intro a
    let j := W.X a
    simp only [Coeffs.Hom.rg_app, Coeffs.Arrow.rg_app, Opposite.unop_op]
    exact (hg j).cart (hb j) (hb j) ((A.smulMap t).app j) (ht j)
  rw [Coeffs.cellCx_smulMap, Coeffs.cellCx_smulMap] at sq
  exact Cx.Hom.smulLocal_of_map ((g.linear_pullArrow A).cellCx W) sq.comm.symm sq.qiso

lemma CDGA.qiso_smulMap (A : CDGA) (c : R →+* A.constants)
    (h : IsUnit (c t).val) :
    letI := A.scalar c
    (A.cx.smulMap t).Qiso :=
  letI := A.scalar c
  Cx.Hom.qiso_of_bijective _ fun i => h.smul_bijective (β := A.cx.E i)

lemma CDGACoeffs.ConstMap.centered_of_closed {A : CDGACoeffs S}
    (c : A.ConstMap R) (hg : g.IsClosedSubspace)
    (hb : ∀ j, (A.cx.obj j).BoundedBelow)
    (ht : ∀ j, ∀ p ∉ Set.range (g.app j), IsUnit (((c.app j).app p) t).val)
    (W : Cell J) :
    letI := c.scalar
    MumfordTate.M.Centered g A.cx t W :=
  letI := c.scalar
  .of_closed hg hb (fun j p h => CDGA.qiso_smulMap ((A.obj j).stalk p) ((c.app j).app p) (ht j p h)) W

lemma DiffCoeffs.Over.centered_of_closed {P : PLRingCoeffs S}
    {D : DiffCoeffs P} {σ : ∀ j, R →+* (P.obj j).A.Sections}
    (h : D.Over σ) (hg : g.IsClosedSubspace)
    (ht : ∀ j, ∀ p ∉ Set.range (g.app j), IsUnit (σ j t p ()))
    (W : Cell J) :
    letI := h.constMap.scalar
    MumfordTate.M.Centered g D.cdga.cx t W :=
  h.constMap.centered_of_closed hg
    (fun j => ⟨0, fun p => CDGA.isGE_zero _ ((D.obj j).stalk p).cdga_nonneg⟩)
    (fun j p hp => (ht j p hp).map ((D.obj j).stalk p).base)
    W

end OAI.NumberTheory.Transcendence

open AlgebraicGeometry

lemma AlgebraicGeometry.Scheme.Hom.isUnit_spStalk
    {X : Scheme} {R : Type} [CommRing R] (f : X ⟶ Sp R) (x : X) (t : R) :
    IsUnit (f.spStalk x t) ↔ t ∉ (f x).asIdeal := by
  rw [spStalk_apply, spCoord_def, rawMap_apply,
      isUnit_map_iff (f.mapOs x), Sp.raw_unit_iff]

namespace OAI.NumberTheory.Transcendence
variable {J : Type*} [Category* J]
variable {R : Type} [CommRing R] {t : R}
variable {T : Sites J}

theorem LogFam.centered_of_closed {S : LogSch} (F : J ⥤ LogFam S)
    (q : S.X ⟶ Sp R) {g : T.Map (sites F)} (hg : g.IsClosedSubspace)
    (ht : ∀ j, ∀ p ∉ Set.range (g.app j),
      t ∉ (((F.obj j).π.hom ≫ q) p).asIdeal)
    (W : Cell J) :
    Centered F q.spSections g t W := by
  refine (diffs_over F q.spSections).centered_of_closed hg ?_ W
  intro j p hp
  have h := (((F.obj j).π.hom ≫ q).isUnit_spStalk _ _).mpr (ht j p hp)
  rw [Scheme.Hom.comp_spStalk] at h
  exact h

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence

namespace Geom.IsClosedSubspace
variable {S T : Site.{0}} {g : Geom S T} {U : Site}

lemma cancel_pt (h : g.IsClosedSubspace) {a b : Geom U S}
    (e : ∀ p, g (a p) = g (b p)) : a = b := by
  cases h with
  | mk h => exact TopSite.geom_ext (fun p => h.injective (e p))

lemma cancel (h : g.IsClosedSubspace) {a b : Geom U S}
    (e : g.comp a = g.comp b) : a = b :=
  h.cancel_pt (congrFun (congrArg pt e))

lemma lifts (h : g.IsClosedSubspace) (k : Geom U T)
    (hk : ∀ p, k p ∈ Set.range g) :
    ∃ a : Geom U S, g.comp a = k := by
  cases h with
  | @mk X Y _ _ f h =>
    choose a ha using hk
    refine ⟨{
      pt := a
      over A := {
        Good := fun _ => True
        res := fun _ _ _ => trivial
        locality := fun _ => trivial
        exists_good := ?_
        local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, U.map_id _ _, fun _ _ => Subsingleton.elim _ _⟩ }
      map _ _ _ _ := trivial
    }, TopSite.geom_ext ha⟩
    obtain ⟨V, o, e⟩ := h.isInducing.isOpen_iff.mp A.isOpen
    have hv (p) : k p ∈ V ↔ a p ∈ A := by rw [← ha]; exact Set.ext_iff.mp e (a p)
    intro p hp
    obtain ⟨B,b,s,-⟩ := (k.over ⟨V,o⟩).exists_good (p := p) ⟨(hv p).mpr hp.down⟩
    exact ⟨B, b, fun q x => ⟨(hv q).mp (s q x).down⟩, trivial, Subsingleton.elim ..⟩
end Geom.IsClosedSubspace

variable {J : Type*} [Category* J]

namespace Sites.Map.IsClosedSubspace
variable {S T : Sites J} {g : S.Map T} {U : Sites J}

lemma cancel_pt (h : g.IsClosedSubspace) {a b : U.Map S}
    (e : ∀ j p, g.app j (a.app j p) = g.app j (b.app j p)) : a = b :=
  Sites.Map.ext (funext fun j => (h j).cancel_pt (e j))

lemma cancel (h : g.IsClosedSubspace) {a b : U.Map S}
    (e : g.comp a = g.comp b) : a = b :=
  h.cancel_pt (fun j p => congrArg (fun k => k.app j p) e)

lemma lifts (h : g.IsClosedSubspace) (k : U.Map T)
    (hk : ∀ j p, k.app j p ∈ Set.range (g.app j)) :
    ∃ a : U.Map S, g.comp a = k := by
  choose a ha using fun j => (h j).lifts _ (hk j)
  refine ⟨⟨a, ?_⟩, Sites.Map.ext (funext ha)⟩
  intro i j f
  apply (h j).cancel
  rw [← Geom.comp_assoc, ← Geom.comp_assoc (g.app j), ha, ← g.naturality,
      Geom.comp_assoc, ha, k.naturality]

end Sites.Map.IsClosedSubspace

namespace LogFam

attribute [local irreducible] DR DMap.hcell hunit

variable {S T : LogSch}
variable {F : J ⥤ LogFam S} {G : J ⥤ LogFam T} {u : T ⟶ S}
variable {R A : Type} [CommRing R] [CommRing A]

open Polynomial

/-- A suitable center for reading a series. -/
structure CoversZero (F : J ⥤ LogFam S) (q : S.X ⟶ Sp R[X])
    {U : Sites J} (g : U.Map (sites F)) : Prop where
  closed : g.IsClosedSubspace
  unit (j) (p) : p ∉ Set.range (g.app j) →
    Polynomial.X ∉ (((F.obj j).π.hom ≫ q) p).asIdeal

namespace CoversZero
variable {q : S.X ⟶ Sp R[X]} {U : Sites J} {g : U.Map (sites F)}

lemma centered (h : CoversZero F q g) (W : Cell J) :
    Centered F q.spSections g Polynomial.X W :=
  centered_of_closed F q h.closed h.unit W

lemma test (h : CoversZero F q g) (f : DMap G F u) (q' : T.X ⟶ Sp A) (σ : R[X] →+* A)
    (e : u.hom ≫ q = q' ≫ Sp.map σ) (hn : IsNilpotent (σ Polynomial.X)) :
    ∃ a : (sites G).Map U, g.comp a = f.sitesMap := by
  apply h.closed.lifts
  intro j p
  by_contra hp
  apply h.unit _ _ hp
  change Polynomial.X ∈ (((f.app j).hom.hom ≫ (F.obj j).π.hom ≫ q) p).asIdeal
  rw [← Category.assoc, (f.app j).w_hom, Category.assoc, e]
  change σ Polynomial.X ∈ (q' ((G.obj j).π.hom p)).asIdeal
  obtain ⟨n, hn⟩ := hn
  exact (q' ((G.obj j).π.hom p)).isPrime.mem_of_pow_mem _ (hn.symm ▸ Ideal.zero_mem _)

end CoversZero

variable {W : Cell J} {i : ℤ} {ι : Type*} [Fintype ι]

/-- Center data witnessing that `v` is an expansion of a marked class.
Only vectors `b` in cohomology need be specified as parameters; no
basis proof. -/
structure Stencil (F : J ⥤ LogFam S) (q : S.X ⟶ Sp R[X])
    (b : ι → hcell F W i) (v : ι → PowerSeries R) where
  U : Sites J
  g : U.Map (sites F)
  covers : CoversZero F q g
  z : U.hcellZ W i
  tied (n : ℕ) :
    letI := drScalar F q.spSections
    Tied F q.spSections g (Polynomial.X ^ n) z
      (∑ j, PowerSeries.trunc n (v j) • b j)

namespace Stencil

variable {q : S.X ⟶ Sp R[X]} {b : ι → hcell F W i} {v : ι → PowerSeries R}
variable (d : Stencil F q b v)

lemma closed : d.g.IsClosedSubspace := d.covers.closed

/-- Reading on tests where `X ^ n` vanishes. -/
theorem read (f : DMap G F u) (q' : T.X ⟶ Sp A) (σ : R[X] →+* A)
    (e : u.hom ≫ q = q' ≫ Sp.map σ) {n : ℕ} (hn : σ Polynomial.X ^ n = 0) :
    letI := drScalar G q'.spSections
    ∃ a : (sites G).Map d.U,
      d.g.comp a = f.sitesMap ∧
      ∑ j, σ (PowerSeries.trunc n (v j)) • f.hcell W i (b j) =
      hunit G W i (a.hcellZ W i d.z) := by
  let := drScalar F q.spSections
  let := drScalar G q'.spSections
  obtain ⟨a, ha⟩ := d.covers.test f q' σ e ⟨n, hn⟩
  refine ⟨a, ha, ?_⟩
  have s : ∀ r, u.mapSec (q.spSections r) = q'.spSections (σ r) :=
    DFunLike.congr_fun (Scheme.Hom.liesOver_spSections e)
  have h := (d.tied n).specialize f σ s a ha.symm
  rw [_root_.map_pow, hn, _root_.map_sum] at h
  simp_rw [f.hcell_smul σ s] at h
  exact h.eq_of (zero_smul _)

end Stencil

def stencil {q : S.X ⟶ Sp R[X]} {U : Sites J} {g : U.Map (sites F)}
    (h : CoversZero F q g) (hn : HNoeth F q.spSections W (i+1))
    (z : U.hcellZ W i) (b : HBasis F q.spSections W i ι) :
    Stencil F q b (series F q.spSections g z b) where
  U := U
  g := g
  covers := h
  z := z
  tied := jet_series (h.centered W) hn z b

end LogFam

namespace MumfordTate.M

open Polynomial
variable {R S : Type} [CommRing R] [CommRing S]

abbrev centerIn (F : J ⥤ SchFT R[X]) :
    (topSites.pre (F ⋙ centerSpace R)).Map (topSites.pre (F ⋙ zariski _)) :=
  topSites.preMap (Functor.whiskerLeft F (centerInc R))

lemma closed_centerIn (F : J ⥤ SchFT R[X]) : (centerIn F).IsClosedSubspace :=
  fun _ => .mk (closedEmbedding_centerInc _)

lemma centerIn_covers (F : J ⥤ SchFT R[X]) (j : J) (p : (F.obj j).X)
    (h : p ∉ Set.range ((centerIn F).app j)) :
    X ∉ ((F.obj j).π p).asIdeal :=
  fun hp => h ⟨⟨p, hp⟩, rfl⟩

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}
variable {F : Cube ι ⥤ SchFT R[X]} {G : Cube ι ⥤ SchFT S[X]}

open Beacon
variable {σ : R[X] →+* S[X]} (a : SFT.CartNat (Sp.map σ) G F) (h : X ∣ σ X)

omit [LinearOrder ι] [Fintype ι] in
lemma centerIn_square :
    (topSites.preMap (cartZariski a)).comp (centerIn G) =
      (centerIn F).comp (centerSitesMap a h) :=
  Sites.Map.ext (funext fun _ => TopSite.geom_ext (fun _ => rfl))

lemma hcellZ_zeta [CenterExcision] (b : Beacon F r) :
    (centerSitesMap a h).hcellZ (Cube.baseCell ι) r b.zeta =
      (b.baseChange a h).zeta :=
  b.restrict_zeta a h

end MumfordTate.M
end OAI.NumberTheory.Transcendence
