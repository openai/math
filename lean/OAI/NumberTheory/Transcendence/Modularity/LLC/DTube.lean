module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BWhole
public import OAI.NumberTheory.Transcendence.Deep.Et.Loc

/-!
# Tubes of a special-fiber point

The tube here uses ordinary schemes: strict localization on whole, times
Qpbar over UR. Functoriality for all levels/pullbacks and inertia.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

lemma OverPoint.isIso_mapLocTo_of_etaleAt {X Y : Scheme.{0}} (x : X.GeomPt)
    (f : X ⟶ Y) (y : Y.GeomPt) (e : x.push f = y) (hf : f.EtaleAt x.center) :
    IsIso (x.mapLocTo f y e) := by
  obtain ⟨U, hx, het⟩ := hf.nhds
  obtain ⟨t⟩ := (x.nonempty_lift_iff U.ι).mpr ⟨⟨_, hx⟩, rfl⟩
  have : IsIso (t.up.mapLocTo U.ι x t.push_up ≫ x.mapLocTo f y e) := by
    rw [mapLocTo_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (t.up.mapLocTo U.ι x t.push_up) _

namespace Modularity.LLC

open Arith Arith.Local

variable {q : Nat.Primes} {m n l : Lvl}

/-- Geometric point in the whole model. -/
@[implicit_reducible] def wholeGeom (x : (X m).pt (kBar q)) : (whole q m).GeomPt :=
  .of (Fiber.point x (algebraMap (UR q) (kBar q))).hom

@[simp] lemma wholeGeom_center (x : (X m).pt (kBar q)) : (wholeGeom x).center = wholePt x := by
  rw [wholePt_eq]; exact ((wholeGeom x).hom_apply _).symm

variable {x : (X m).pt (kBar q)} {y : (X n).pt (kBar q)} {z : (X l).pt (kBar q)}

lemma wholeGeom_push (f : X m ⟶ X n) (h : f.pt x = y) :
    (wholeGeom x).push (Fiber.xmap _ f) = wholeGeom y := by
  subst y
  exact congrArg (fun z : (whole q n).pt (kBar q) => Scheme.GeomPt.of z.hom)
    (show (Fiber.xmap _ f).pt (Fiber.point x _) = _ from by simp [Fiber.xmap])

def Tube.locBase (x : (X m).pt (kBar q)) : (wholeGeom x).loc ⟶ Sp (UR q) :=
  (wholeGeom x).locMap ≫ Fiber.snd _ _

/-- The scheme-theoretic tube. -/
def tube (x : (X m).pt (kBar q)) :=
  pullback (Tube.locBase x) (Sp.map (algebraMap (UR q) (Qpbar q)))

namespace Tube

section
variable (x : (X m).pt (kBar q))

def fst : tube x ⟶ (wholeGeom x).loc := pullback.fst _ _

def snd : tube x ⟶ Sp (Qpbar q) := pullback.snd _ _

lemma isPullback :
    IsPullback (fst x) (snd x) (locBase x) (Sp.map (algebraMap (UR q) (Qpbar q))) :=
  IsPullback.of_hasPullback ..

/-- Forget strict localization. -/
def inc : tube x ⟶ Fiber (X m) (Qpbar q) :=
  Fiber.lift (fst x ≫ (wholeGeom x).locMap ≫ Fiber.fst _ _) (snd x)

@[reassoc] lemma inc_snd : inc x ≫ Fiber.snd _ _ = snd x := Fiber.lift_snd ..

lemma inc_base :
    inc x ≫ Fiber.base _ (UR q) _ = fst x ≫ (wholeGeom x).locMap := by
  apply Fiber.hom_ext
  · simp [Fiber.base, Fiber.bmap, inc]
  · simpa [Fiber.base, Fiber.bmap, inc, locBase] using (isPullback x).w.symm

lemma isPullback_inc :
    IsPullback (inc x) (fst x) (Fiber.base (X m) (UR q) (Qpbar q)) (wholeGeom x).locMap := by
  apply IsPullback.of_right _ (inc_base x) (Fiber.isPullback_bmap ..).flip
  rw [inc_snd]
  exact (isPullback x).flip

end

section
variable (f : X m ⟶ X n) (σ : inertia q) (h : f.pt x = y)

abbrev locMap (h : f.pt x = y) : (wholeGeom x).loc ⟶ (wholeGeom y).loc :=
  (wholeGeom x).mapLocTo _ _ (wholeGeom_push f h)

lemma isIso_locMap (het : (Fiber.xmap _ f).EtaleAt (wholePt x)) : IsIso (locMap f h) :=
  OverPoint.isIso_mapLocTo_of_etaleAt _ _ _ _ (by rwa [wholeGeom_center])

@[reassoc] lemma locMap_locBase : locMap f h ≫ locBase y = locBase x := by
  simp [locBase, locMap, Fiber.xmap]

/-- Tube pullback map at a specified pair of points, combining the given scheme map with
the inertia action. -/
def map (f : X m ⟶ X n) (σ : inertia q) (h : f.pt x = y) : tube x ⟶ tube y :=
  pullback.map _ _ _ _ (locMap f h) (Sp.map (gMap _ σ.val)) (𝟙 _)
    (by rw [Category.comp_id, locMap_locBase])
    (by rw [Category.comp_id, ← Sp.map_comp, ← algebraMap_gMap, gMap_inertia_UR σ.property,
      RingHom.comp_id])

@[reassoc] lemma map_fst : map f σ h ≫ fst y = fst x ≫ locMap f h :=
  pullback.lift_fst ..

@[reassoc] lemma map_snd : map f σ h ≫ snd y = snd x ≫ Sp.map (gMap _ σ.val) :=
  pullback.lift_snd ..

lemma isIso_map (het : (Fiber.xmap _ f).EtaleAt (wholePt x)) : IsIso (map f σ h) := by
  have := isIso_locMap f h het
  have : IsIso (Sp.map (gMap (Qpbar q) σ.val)) :=
    ⟨Sp.map (gMap _ σ.val⁻¹), by rw [← Sp.map_comp, ← gMap_mul, mul_inv_cancel, gMap_one, Sp.map_id],
      by rw [← Sp.map_comp, ← gMap_mul, inv_mul_cancel, gMap_one, Sp.map_id]⟩
  unfold map tube; infer_instance

@[reassoc] lemma map_inc :
    map f σ h ≫ inc y = inc x ≫ Fiber.map f (gMap _ σ.val) := by
  apply Fiber.hom_ext
  · simp [inc, map_fst_assoc, locMap, Fiber.xmap]
  · simp [inc_snd, inc_snd_assoc, map_snd]

lemma locMap_congr {f g : X m ⟶ X n} {h : f.pt x = y} {k : g.pt x = y} (e : f = g) :
    locMap f h = locMap g k := by subst g; rfl

lemma map_congr {f g : X m ⟶ X n} {σ τ : inertia q} {h : f.pt x = y} {k : g.pt x = y}
    (e : f = g) (e' : σ = τ) : map f σ h = map g τ k := by subst g; subst τ; rfl

lemma locMap_id (x : (X m).pt (kBar q)) :
    locMap (𝟙 _) (Scheme.pt.pt_id x) = 𝟙 _ := by
  simp [locMap, Fiber.xmap]

lemma map_id (x : (X m).pt (kBar q)) :
    map (𝟙 _) 1 (Scheme.pt.pt_id x) = 𝟙 _ := by
  apply (isPullback x).hom_ext
  · simp [map_fst, locMap_id]
  · simp [map_snd]

variable (g : X n ⟶ X l) (τ : inertia q) (k : g.pt y = z)

lemma locMap_comp : locMap f h ≫ locMap g k =
    locMap (f ≫ g) (by rw [Scheme.pt.pt_comp, h, k]) := by
  simp [locMap, OverPoint.mapLocTo_comp, Fiber.xmap_comp]

lemma map_map : map f σ h ≫ map g τ k =
    map (f ≫ g) (σ * τ) (by rw [Scheme.pt.pt_comp, h, k]) := by
  apply (isPullback z).hom_ext
  · simp only [Category.assoc, map_fst, map_fst_assoc, locMap_comp]
  · simp only [Category.assoc, map_snd, map_snd_assoc, Subgroup.coe_mul, gMap_mul, Sp.map_comp]

end

end Tube
end Modularity.LLC
end OAI.NumberTheory.Transcendence
