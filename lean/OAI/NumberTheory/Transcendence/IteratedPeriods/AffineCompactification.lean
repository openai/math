module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedPair
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeAlong
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Smooth compactifications of affine families

A relative smooth projective scheme with constant fiber dimension
compactifies the affine chart by a relative simple normal-crossing divisor.
Its boundary intersections form a cubical cell compatible with base change.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

structure AffineCompactification (R : Type) [CommRing R] extends SnPair (Sp R) where
  /-- Stored rather than canonical-choice, for compatibility with the
  construction of cells on concrete cubes. Users needing the instance
  can use `letI := M.ft`. -/
  [ft : Fintype Label]
  d : ℕ
  rdim_eq (x : bar.X) : bar.π.rdim x = d
  hyperplane :
    ∃ (ι : Type) (_ : Finite ι) (e : bar.X ⟶ PSpace ι) (i : ι),
      IsClosedImmersion (Limits.prod.lift bar.π e) ∧
      ∀ x, e x ∈ PSpace.chart i ↔ x ∈ Set.range j.hom

namespace AffineCompactification

variable {R S : Type} [CommRing R] [CommRing S] (M : AffineCompactification R)

abbrev cube : Cube M.Label ⥤ SFT (Sp R) := M.bar.closedCube M.D

theorem isClosedCube : Cube.IsClosedCube M.cube M.D := M.bar.isClosedCube _

abbrev cell : Cell (SFT (Sp R)) :=
  letI := M.ft
  Cube.cell M.cube

theorem cell_smooth (i) : Smooth (M.cell.X i).π :=
  M.isClosedCube.smooth M.snc i

theorem cell_projective (i) : IsProjective (M.cell.X i).π :=
  M.isClosedCube.projective M.projective i

/-- Geometric base change (constituents definitionally as for `SnPair`). -/
@[implicit_reducible] def baseChange (u : R →+* S) : AffineCompactification S where
  toSnPair := M.toSnPair.baseChange (Sp.map u)
  ft := M.ft
  d := M.d
  rdim_eq x :=
    (Scheme.Hom.rdim_baseChange (M.bar.cart (Sp.map u)).pb x).trans (M.rdim_eq _)
  hyperplane := by
    obtain ⟨ι, fin, e, i, cl, eq⟩ := M.hyperplane
    let c := M.bar.cart (Sp.map u)
    refine ⟨ι, fin, c.hom ≫ e, i, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback c.pb e) cl, fun x => ?_⟩
    change _ ↔ x ∈ Set.range (M.j.baseChange (Sp.map u)).hom
    rw [SnPair.range_pullback (SFT.comm_baseChange M.j (Sp.map u)).pb]
    exact eq (c.hom x)

section Compare

open Scheme.IdealSheafData Cube

/-- Extend a Cartesian comparison at the empty boundary intersection
to every intersection when the boundary ideals are pullbacks. -/

theorem exists_cartNat_of_ideal_comap_eq {ι : Type} {T S : Scheme.{0}} {u : T ⟶ S}
    {J : Cube ι ⥤ SFT T} {K : Cube ι ⥤ SFT S}
    {D : ι → (J.obj empty).X.IdealSheafData}
    {E : ι → (K.obj empty).X.IdealSheafData}
    (h : IsClosedCube J D) (g : IsClosedCube K E)
    (b : SFT.Cart u (J.obj empty) (K.obj empty))
    (e : ∀ i, (E i).comap b.hom = D i) :
    ∃ d : SFT.CartNat u J K, d.app empty = b := by
  have hc (a : Cube ι) : ∃ c : SFT.Cart u (J.obj a) (K.obj a),
      (J.map (stop a)).hom ≫ b.hom = c.hom ≫ (K.map (stop a)).hom := by
    let j := J.map (stop a)
    let k := K.map (stop a)
    have : IsClosedImmersion j.hom := h.closed _
    have : IsClosedImmersion k.hom := g.closed _
    have ker : k.hom.ker.comap b.hom = j.hom.ker := by
      rw [g.ker_stop, h.ker_stop, (map_gc b.hom).l_iSup]
      simp only [e]
    obtain ⟨φ,hφ⟩ : ∃ φ, φ ≫ k.hom = j.hom ≫ b.hom :=
      ⟨_, IsClosedImmersion.lift_fac _ _
        (by rw [Scheme.Hom.ker_comp, le_map_iff_comap_le, ker])⟩
    have pb : IsPullback φ j.hom k.hom b.hom :=
      (isPullback_of_isClosedImmersion _ _ _ _ hφ.symm ker).flip
    refine ⟨⟨φ,?_⟩, hφ.symm⟩
    rw [← j.over, ← k.over]
    exact pb.paste_vert b.pb
  choose c hc using hc
  have c0 : c empty = b := by
    apply SFT.Cart.ext
    simpa only [show stop (empty : Cube ι) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
        SFT.id_hom, Category.id_comp, Category.comp_id] using (hc empty).symm
  refine ⟨⟨c,fun {a z} t => ?_⟩, c0⟩
  have := g.closed (stop z)
  change (J.map t).hom ≫ (c z).hom = (c a).hom ≫ (K.map t).hom
  rw [← cancel_mono (K.map (stop z)).hom, Category.assoc, ← hc z,
    Category.assoc (c a).hom, ← SFT.comp_hom (K.map t), ← K.map_comp,
    ← Category.assoc, ← SFT.comp_hom, ← J.map_comp]
  exact hc a

end Compare

variable (u : R →+* S)

theorem exists_cubeCart :
    ∃ d : SFT.CartNat (Sp.map u) (M.baseChange u).cube M.cube,
      d.app Cube.empty = M.bar.cart (Sp.map u) :=
  exists_cartNat_of_ideal_comap_eq (M.baseChange u).isClosedCube M.isClosedCube (M.bar.cart (Sp.map u)) (fun _ => rfl)

def cubeCart : SFT.CartNat (Sp.map u) (M.baseChange u).cube M.cube :=
  (M.exists_cubeCart u).choose

theorem cubeCart_empty : (M.cubeCart u).app Cube.empty = M.bar.cart (Sp.map u) :=
  (M.exists_cubeCart u).choose_spec

def cart : Cell.Along (M.baseChange u).cell M.cell (Sp.map u) :=
  letI := (M.baseChange u).ft
  Cube.along (M.cubeCart u)

theorem isCart_cart : (M.cart u).IsCart :=
  letI := (M.baseChange u).ft
  Cube.isCart_along (M.cubeCart u)

end AffineCompactification

/-- Spread an affine compactification and its cell from a localization, onto a principal
open carrying that localization. The Cartesian comparison we need is on
the resulting cells; no coherence of multiple choices is required. -/
class CompactificationSpreading : Prop where
  spread {R : Type} [CommRing R] (m : Submonoid R)
      {A : Type} [CommRing A] [Algebra R A] [IsLocalization m A] (M : AffineCompactification A) :
    ∃ r ∈ m, ∃ N : AffineCompactification (Localization.Away r), N.d = M.d ∧
      ∀ u : Localization.Away r →+* A,
        u.comp (algebraMap _ _) = algebraMap R A →
        ∃ c : Cell.Along M.cell N.cell (Sp.map u), c.IsCart

end OAI.NumberTheory.Transcendence.IteratedPeriods
