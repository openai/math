module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI
import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Building albums from positive-domain naked observations

Here the observations come from a portrait with passive arrows
on the naked wiring, asked only at positive packets.
The observations use a metal, followed by zeroth cohomology.
A ray (lighted pencil) in this domain gives us a band if a
sample grid is available at the appropriate shape and height.

Since the same viewer is used through multiple pencils, separate
the choice of wirings from the pencils.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.CategoryTheory DG Probe
open scoped Ac

variable {T : Type} [Category.{0} T] {C : DGCat.{0}} [Stable C]
    {D : DGCat.{0}} [Stable D] {S E : Ac.{0}} (F : AF S E)

/-- Observations for an Album. -/
structure Facet (C : DGCat.{0}) [Stable C] (D : DGCat.{0}) [Stable D] (T : Type)
    [Category.{0} T] (E : Ac.{0}) where
  see : C.Obj ⥤ T ⥤ D.Obj
  exact (i) : TriCat.Exact (C := C.triCat) (D := D.triCat) (see.flip.obj i)
  detector : AF D.triCat.ac E

namespace Facet
variable (v : Facet C D T E)

abbrev gamma (i : T) : AF C.triCat.ac E :=
  (v.exact i).af.seq v.detector

def map {i j : T} (f : i ⟶ j) : AT (v.gamma i) (v.gamma j) where
  app X := v.detector.map (D.triCat.packMor ((v.see.obj (C.triCat.unpack X)).map f))
  natural g :=
    (v.detector.map_seq ..).symm.trans ((congrArg (fun f => v.detector.map
      (D.triCat.packMor f)) ((v.see.map g.untri).naturality f).symm).trans
      (v.detector.map_seq ..))

structure Labeling (F : AF S E) where
  seed : C.triCat.ac
  ok : T → Prop
  wire : Subtype ok → S
  read (i : Subtype ok) : IsoA (F (wire i)) (v.gamma i seed)
  arrow {i j : Subtype ok} : (i.val ⟶ j.val) → Mor (wire i) (wire j)

variable {v F}
namespace Labeling
variable (a : v.Labeling F)

abbrev album : Album F C.triCat (Subtype a.ok) where
  seed := a.seed
  view i := v.gamma i
  wire := a.wire
  read := a.read

def Passive : Prop :=
  ∀ i j f, (a.read i).hom ≫ₐ (v.map f).app a.seed =
    F.map (a.arrow f) ≫ₐ (a.read j).hom

variable {d pad : ℕ} (p : Plate d pad)

abbrev Rim (g : Line ℚ (one d) ⥤ T) : Prop :=
  ∀ x, a.ok (g.obj (ln d (p.grade x)))

variable (g : Line ℚ (one d) ⥤ T) (r : a.Rim p g)

/-- Grid band. -/
abbrev band (r : a.Rim p g) : a.album.Band p.panel where
  tile x := ⟨_, r x⟩
  edge t k j i := v.map (g.map (p.cross t k j i))
  printArrow t k j i := a.arrow (g.map (p.cross t k j i))

lemma correct (h : a.Passive) : (a.band p g r).Matches :=
  fun t k j i => h ⟨_,r (t.pt i)⟩ ⟨_,r (t.pt j)⟩ (g.map (p.cross t k j i))

end Labeling

def package (A : TriCat.{0}) {X Y : A} (e : X ≅ Y) : IsoA (A.pack X) (A.pack Y) :=
  ⟨A.packMor e.hom,A.packMor e.inv,e.hom_inv_id,e.inv_hom_id⟩

section Pencil
open CategoryTheory.Functor

variable {d : ℕ} (v : Facet C D T E) (g : Line ℚ (one d) ⥤ T)
    (j : C.triCat ⥤ (cat ℚ (one d) D).triCat)

abbrev Compare :=
  v.see ⋙ (whiskeringLeft ..).obj g ≅ j ⋙ (Probe.panel _ _ D).flip

variable {v g j}

def inspect (h : TriCat.Exact j) (e : v.Compare g j) (x : ℚ) :
    AI (v.gamma (g.obj (ln d x))) (h.af.seq (Plate.sight d v.detector x)) where
  app X := v.detector.iso (package D.triCat ((e.app (C.triCat.unpack X)).app (ln d x)))
  natural f := by
    have eq := congrArg (fun a => NatTrans.app a (ln d x)) (e.hom.naturality f.untri)
    exact (v.detector.map_seq ..).symm.trans
      ((congrArg (fun p => v.detector.map (D.triCat.packMor p)) eq).trans
        (v.detector.map_seq ..))

lemma inspect_map (h : TriCat.Exact j) (e : v.Compare g j)
    {x y : ℚ} (f : ln d x ⟶ ln d y) (X : C.triCat.ac) :
    (v.map (g.map f)).app X ≫ₐ ((inspect h e y).app X).hom =
      ((inspect h e x).app X).hom ≫ₐ (Plate.sightMap v.detector f).app (h.af X) :=
  (v.detector.map_seq ..).symm.trans
    ((congrArg (fun p => v.detector.map (D.triCat.packMor p))
      ((e.hom.app _).naturality f)).trans (v.detector.map_seq ..))

namespace Labeling

variable (a : v.Labeling F) {pad : ℕ} (p : Plate d pad)

lemma agrees (r : a.Rim p g) (h : TriCat.Exact j) (e : v.Compare g j) :
    (a.band p g r).raster.Agrees (p.draw h v.detector) :=
  ⟨fun _ => inspect h e _, fun t k j i X => inspect_map h e (p.cross t k j i) X⟩

variable [PricingAPI] [Abel E] [Measured E] (P : Price D.triCat)
  (c : P.Complete) {h : ℚ} {q q' : Price C.triCat}

theorem fits (r : a.Rim p g) (pass : a.Passive)
    (ready : p.Ready h) (z : P.Zeroth v.detector)
    (disp : q.Display (price (one d) ⟨P,c⟩ (pt (Plate.z h))) j)
    (near : q.Close q' (1/1000)) (e : v.Compare g j) :
    (a.band p g r).Fits p.budget q' :=
  ⟨a.correct p g r pass,ready.projects z disp near (a.agrees p r _ e)⟩

end Labeling
end Pencil

variable (v)
def BrightAt (P : Price D.triCat) (i : T) (X : C.triCat) : Prop :=
  P.Ioc (-(1/2)) (1/2) ((v.see.obj X).obj i)

lemma bright_pos [Abel E] [Measured E] {P : Price D.triCat} (z : P.Zeroth v.detector)
    (i : T) (X : C.triCat) (h : v.BrightAt P i X) :
    Above (v.gamma i) 0 X ∧ Below (v.gamma i) 0 X :=
  ⟨((z.ge_pre (v.exact i)).mpr (P.high_ge h.1)).step_zero (by norm_num),
    ((z.low_pre (v.exact i)).mpr h.2).step_zero (by norm_num)⟩

def gammaIso {i j : T} (e : i ≅ j) : AI (v.gamma i) (v.gamma j) where
  app X := v.detector.iso (package D.triCat ((v.see.obj (C.triCat.unpack X)).mapIso e))
  natural f := (v.map e.hom).natural f

/-- A lighted-ray certificate at a price. -/
def Ray [PricingAPI] {d : ℕ} (P : Price D.triCat) (h : ℚ) (q : Price C.triCat)
    (g : Line ℚ (one d) ⥤ T) : Prop :=
  ∃ (c : P.Complete) (q₀ : Price C.triCat) (j : _),
    q₀.Display (price (one d) ⟨P,c⟩ (pt (Plate.z h))) j ∧
    q₀.Close q (1/1000) ∧ Nonempty (v.Compare g j)

variable {v} [PricingAPI] {d : ℕ} (a : v.Labeling F) (P : Price D.triCat) (h : ℚ)

namespace Labeling

def OpenRay (g : Line ℚ (one d) ⥤ T) : Prop :=
  ∀ x : ℚ, 0 ≤ x → a.ok (g.obj (ln d x))

def Through (q : Price C.triCat) (i : T) : Prop :=
  ∃ g : Line ℚ (one d) ⥤ T, v.Ray P h q g ∧ a.OpenRay g ∧
    Nonempty (i ≅ g.obj (ln d 0))

variable [Abel E] [Measured E]

open Filter

theorem rooms {J : Type*} {φ : Filter J} [φ.NeBot] (q : J → Price C.triCat)
    (z : P.Zeroth v.detector) (pa : a.Passive)
    (many : ∀ i, a.ok i → ∀ᶠ j in φ, a.Through (d := d) P h (q j) i)
    (p : Plate d 0) (ready : p.Ready h) : a.album.Rooms p.panel p.budget := by
  refine Album.rooms_at (φ := φ) q fun i => (many _ i.2).mono fun j hj => ?_
  obtain ⟨g,⟨c,_,_,disp,near,⟨e⟩⟩,rim,⟨t⟩⟩ := hj
  have r : a.Rim p g := fun x => rim _ (p.grade_nonneg x)
  refine ⟨a.band p g r,a.fits p P c r pa ready z disp near e,p.zero,?_⟩
  change Nonempty (AI (v.gamma i) (v.gamma (g.obj (ln d (p.grade p.zero)))))
  rw [Plate.grade_zero]
  exact ⟨v.gammaIso t⟩

end Labeling
end Facet
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
