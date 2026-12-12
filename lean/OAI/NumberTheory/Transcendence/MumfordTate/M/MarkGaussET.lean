module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkCenter
public import OAI.NumberTheory.Transcendence.Deep.Et.ToZar
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Deep.Gauss.PX
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-!
# Étale center class and Gauss marker

On a cube of schemes over a local base with center supported at a
beacon, we specify a class (finite coefficients) by requiring the proper
specialization. Used in the context of proper terms over strictly
henselian bases, where existence and uniqueness will follow from proper
base change.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon

/-! Groups and maps. -/

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {A B : Type} [CommRing A] [CommRing B]

abbrev Family (ι : Type) (R : Type) [CommRing R] :=
  Cube ι ⥤ SchFT R

variable {Y : Family ι R} {Z : Family ι S} {V : Family ι T}

abbrev etSitesOf (Y : Family ι R) :=
  etSites.pre (Y ⋙ SFT.forget _)

def etMap {u : Sp S ⟶ Sp R} (a : SFT.CartNat u Z Y) :
    (etSitesOf Z).Map (etSitesOf Y) :=
  etSites.preMap a.toNat

abbrev EtGroup (Y : Family ι R) (r : ℕ) (A : Type) [CommRing A] :=
  (etSitesOf Y).H (Cube.baseCell ι) A r

abbrev etPull {u : Sp S ⟶ Sp R} (a : SFT.CartNat u Z Y) {r : ℕ} :
    EtGroup Y r A →+ EtGroup Z r A :=
  (etMap a).restrict _ _ _

def etOnCube (Y : Family ι R) (r : ℕ) (A : Type) [CommRing A] :
    (Cube.cell Y).Het A r ≃+ EtGroup Y r A :=
  ((Cube.baseCell ι).mapEX Y (SFT.forget _) A (r : ℤ)).toAddEquiv

omit [LinearOrder ι] [Fintype ι] in
lemma etMap_comp {u : Sp S ⟶ Sp R} {v : Sp T ⟶ Sp S}
    (d : SFT.CartNat v V Z) (a : SFT.CartNat u Z Y) :
    etMap (d.comp a) = (etMap a).comp (etMap d) :=
  etSites.preMap_comp d.toNat a.toNat

variable {r : ℕ}

lemma etPull_comp {u : Sp S ⟶ Sp R} {v : Sp T ⟶ Sp S}
    (d : SFT.CartNat v V Z) (a : SFT.CartNat u Z Y) (x : EtGroup Y r A) :
    etPull (d.comp a) x = etPull d (etPull a x) := by
  rw [etPull, etMap_comp, Sites.Map.restrict_comp_apply]

abbrev spCart {f : R →+* S} {g : S →+* T}
    (d : SFT.CartNat (Sp.map g) V Z) (a : SFT.CartNat (Sp.map f) Z Y) :
    SFT.CartNat (Sp.map (g.comp f)) V Y :=
  (d.comp a).cast (Sp.map_comp g f).symm

/-! Going to center. -/

variable {R₀ : Type} [CommRing R₀] {F : Family ι R₀[X]}

def central {f : R₀[X] →+* R} (a : SFT.CartNat (Sp.map f) Y F)
    (h : f X = 0) : Y ⋙ zariski _ ⟶ F ⋙ centerSpace R₀ :=
  toCenter (Functor.whiskerRight a.toNat Scheme.forgetToTop) (by
    intro i x
    change X ∈ (((a.app i).hom ≫ (F.obj i).π) x).asIdeal
    rw [(a.app i).over]
    change f X ∈ ((Y.obj i).π x).asIdeal
    rw [h]
    exact Ideal.zero_mem _)

def centralMap {f : R₀[X] →+* R} (a : SFT.CartNat (Sp.map f) Y F)
    (h : f X = 0) : (etSitesOf Y).Map (centerSites F) :=
  (topSites.preMap (central a h)).comp (etToZar.pre (Y ⋙ SFT.forget _))

set_option backward.isDefEq.respectTransparency.types false in
omit [LinearOrder ι] [Fintype ι] in
lemma centralMap_comp {f : R₀[X] →+* R} (a : SFT.CartNat (Sp.map f) Y F)
    (h : f X = 0) {g : R →+* S} (d : SFT.CartNat (Sp.map g) Z Y) :
    centralMap (spCart d a) (by simp [h]) = (centralMap a h).comp (etMap d) := by
  let v : Z ⋙ zariski _ ⟶ Y ⋙ zariski _ :=
    Functor.whiskerRight d.toNat Scheme.forgetToTop
  have sq :
      (topSites.preMap v).comp (etToZar.pre (Z ⋙ SFT.forget _)) =
        (etToZar.pre (Y ⋙ SFT.forget _)).comp (etMap d) :=
    Sites.Map.ext (funext fun i => etToZar.naturality (d.toNat.app i))
  change (topSites.preMap (v ≫ central a h)).comp (etToZar.pre (Z ⋙ SFT.forget _)) = _
  rw [topSites.preMap_comp, Sites.Map.comp_assoc, sq]
  exact (Sites.Map.comp_assoc (topSites.preMap (central a h)) (etToZar.pre (Y ⋙ SFT.forget _)) (etMap d)).symm

variable (b : Beacon F r)

def etCenter {f : R₀[X] →+* R} (a : SFT.CartNat (Sp.map f) Y F)
    (h : f X = 0) (A : Type) [CommRing A] : EtGroup Y r A :=
  (centralMap a h).contra _ _ (Int.castAddHom A) b.zeta

lemma etCenter_comp {f : R₀[X] →+* R} (a : SFT.CartNat (Sp.map f) Y F)
    (h : f X = 0) {g : R →+* S} (d : SFT.CartNat (Sp.map g) Z Y) :
    b.etCenter (spCart d a) (by simp [h]) A = etPull d (b.etCenter a h A) := by
  rw [etCenter, centralMap_comp, ← Sites.Map.restrict_contra]
  rfl

/-! Lift across a strict local ring. -/

open IsLocalRing

variable [IsLocalRing R] {f : R₀[X] →+* R}

abbrev residueCart (Y : Family ι R) := SFT.cartNat Y (Sp.map (residue R))

def EtLift (a : SFT.CartNat (Sp.map f) Y F)
    (h : residue R (f X) = 0) (x : EtGroup Y r A) : Prop :=
  etPull (residueCart Y) x = b.etCenter (spCart (residueCart Y) a) h A

open Classical in
def strictClass (a : SFT.CartNat (Sp.map f) Y F)
    (h : residue R (f X) = 0) (A : Type) [CommRing A] : EtGroup Y r A :=
  if h' : ∃ x : EtGroup Y r A, b.EtLift a h x then h'.choose else 0

lemma strictClass_spec (a : SFT.CartNat (Sp.map f) Y F)
    (h : residue R (f X) = 0) (he : ∃ x : EtGroup Y r A, b.EtLift a h x) :
    b.EtLift a h (b.strictClass a h A) := by rw [strictClass, dite_eq_left he]; exact he.choose_spec

end OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon

/-!
# Gauss étale marker

Defines the class with p-adic coefficients read at the completed
Gauss point. It depends only on the beacon with model. It is defined by
the specialization conditions of `EtLift`, using that model over the
valuation ring (with a fallback until we prove proper base change).
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {R K : Type} [CommRing R] [CommRing K]

abbrev integralAt (t : R) : ℤ[X] →+* R :=
  eval₂RingHom (Int.castRingHom _) t

lemma integralAt_X (t : R) : integralAt t X = t :=
  eval₂_X ..

lemma comp_integralAt (f : R →+* K) (t : R) :
    f.comp (integralAt t) = integralAt (f t) := by
  ext <;> simp [integralAt]

namespace Stage

variable [Algebra ℚ K]

lemma scale_at (p : Nat.Primes) (x : K) :
    (eval₂RingHom (algebraMap ℚ K) x).comp (Beacon.scale p) = integralAt (p.val * x) := by
  ext <;> simp [integralAt]

variable (S : Stage) {p : Nat.Primes} (M : Beacon.Model S.beacon p)

def modelCart (x : K) : SFT.CartNat (Sp.map (integralAt (p.val * x))) (S.fibers x) M.G :=
  ((S.ptChartCart (S.at_aff x)).comp M.cart).cast
    (by rw [← Sp.map_comp, scale_at])

abbrev modelFiber (t : R) :=
  SFT.baseChangeDiag M.G (Sp.map (integralAt t))

abbrev toModel (t : R) :
    SFT.CartNat (Sp.map (integralAt t)) (S.modelFiber M t) M.G :=
  SFT.cartNat ..

def modelCartTo {t : R} (f : R →+* K) {x : K} (h : f t = p.val * x) :
    SFT.CartNat (Sp.map f) (S.fibers x) (S.modelFiber M t) :=
  (S.modelCart M x).factor (S.toModel M t) _ (by rw [← Sp.map_comp, comp_integralAt, h])

lemma factor_toNat {J : Type*} [Category* J] {X Y Z : Scheme}
    {A : J ⥤ SFT X} {B : J ⥤ SFT Y} {D : J ⥤ SFT Z}
    {u : X ⟶ Z} {v : Y ⟶ Z}
    (a : SFT.CartNat u A D) (b : SFT.CartNat v B D) (w : X ⟶ Y) (e : w ≫ v = u) :
    ((a.factor b w e).comp b).toNat = a.toNat := by
  rw [SFT.CartNat.factor_comp]
  rfl

lemma modelCartTo_comp {t : R} (f : R →+* K) {x : K} (h : f t = p.val * x) :
    ((S.modelCartTo M f h).comp (S.toModel M t)).toNat = (S.modelCart M x).toNat := by
  exact factor_toNat (S.modelCart M x) (S.toModel M t) (Sp.map f)
    (by rw [← Sp.map_comp, comp_integralAt, h])

local instance gaussFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

/-! The Gauss point. -/

open Deep Arith.Local Beacon IsLocalRing

section
variable (p)

abbrev gaussRing := integers (PX.C p.val)

def gaussS : gaussRing p :=
  (p.val : gaussRing p) * ⟨PX.Xc p.val, mem_integers.mpr (PX.norm_Xc p.val).le⟩

lemma residue_gauss : residue (gaussRing p) (integralAt (gaussS p) X) = 0 := by
  have : residue (gaussRing p) p.val = 0 :=
    (residue_eq_zero_iff _).mpr (p_mem_maximalIdeal _ _)
  rw [integralAt_X, gaussS, map_mul, this, zero_mul]

abbrev gaussIncl := algebraMap (gaussRing p) (PX.C p.val)

lemma gaussIncl_s : gaussIncl p (gaussS p) = p.val * PX.Xc p.val := by
  rw [gaussS, map_mul, map_natCast]; rfl

end

def gaussClass (A : Type) [CommRing A] : (S.atPt (PX.Xc p.val)).Het A S.r :=
  (etOnCube (S.fibers _) S.r A).symm
    (etPull (S.modelCartTo M _ (gaussIncl_s p))
      (M.beacon.strictClass (S.toModel M _) (residue_gauss p) A))

def ProjectsGauss (x : (S.atPt (PX.Xc p.val)).ETZ p.val S.r) : Prop :=
  ∀ n, ((S.atPt _).etTower p.val S.r).proj n x = S.gaussClass M (ZMod (p.val^n))

/-- The Gauss étale marker. -/
@[irreducible]
def gaussET : (S.atPt (PX.Xc p.val)).ETZ p.val S.r := by
  classical
  exact if h : ∃ x, S.ProjectsGauss M x then h.choose else 0

lemma gaussET_proj_of_exists (h : ∃ x, S.ProjectsGauss M x) :
    S.ProjectsGauss M (S.gaussET M) := by rw [gaussET, dite_eq_left h]; exact h.choose_spec

end Stage
end OAI.NumberTheory.Transcendence.MumfordTate.M
