module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkScalar
public import OAI.NumberTheory.Transcendence.Deep.Et.Hcell
public import OAI.NumberTheory.Transcendence.Deep.Lisse.StagePBC
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Zero classes and model fiber transitions

Functors on test rings for stage fibers and integral model fibers.
Distinguished étale classes (= images of the center zeta) in fibers
at zero. Proper base change at strictly local rings. Compatibility
in the modulus; application to the Gauss marker.
Formal marker and scalar expansion (formal side). Clearing.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial IsLocalRing

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

lemma cartNat_cast {J : Type*} [Category* J] {X Y : Scheme}
    {F : J ⥤ SFT X} {G : J ⥤ SFT Y} {f g : X ⟶ Y} (a : SFT.CartNat f F G) (e : f = g) :
    (a.cast e).toNat = a.toNat := rfl

lemma cartNat_comp {J : Type*} [Category* J] {X Y Z : Scheme}
    {F : J ⥤ SFT X} {G : J ⥤ SFT Y} {H : J ⥤ SFT Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : SFT.CartNat f F G) (b : SFT.CartNat g G H) :
    (a.comp b).toNat = a.toNat ≫ b.toNat := rfl

namespace Beacon

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {R₀ R S : Type} [CommRing R₀] [CommRing R] [CommRing S]
variable {F : Family ι R₀[X]} {Y : Family ι R} {Z : Family ι S} {r : ℕ}
variable {A B : Type} [CommRing A] [CommRing B]

lemma etOnCube_eq (x : (Cube.cell Y).Het A r) :
    etOnCube Y r A x =
      (Cube.baseCell ι).hcellEX _ A _ ((Cube.baseCell ι).mapEX Y (SFT.forget _) _ _ x) :=
  rfl

attribute [local irreducible] Cell.hcellEX CxSh.god

lemma etOnCube_pull {u : Sp S ⟶ Sp R} (d : SFT.CartNat u Z Y) (x) :
    etOnCube Z r A ((Cube.along d).pullHet A r x) = etPull d (etOnCube Y r A x) := by
  rw [etOnCube_eq, etOnCube_eq]
  dsimp only [Cube.along]
  rw [Cell.Along.mapEX_pullHet_cartAlong, Cell.hcellEX_natEX]
  rfl

lemma etOnCube_post (a : A →+ B) (x) :
    etOnCube Y r B ((Cube.cell Y).postEX (SFT.forget _) r a x) =
      (Sites.Map.id (etSitesOf Y)).contra _ _ a (etOnCube Y r A x) := by
  rw [etOnCube_eq, etOnCube_eq]
  unfold Cube.cell at *
  rw [Cell.mapEX_postEX, Cell.hcellEX_postEX]

attribute [local irreducible] etOnCube

variable (b : Beacon F r) {f : R₀[X] →+* R} (a : SFT.CartNat (Sp.map f) Y F)

def cellCenter (h : f X = 0) (A : Type) [CommRing A] : (Cube.cell Y).Het A r :=
  (etOnCube Y r A).symm (b.etCenter a h A)

lemma post_cellCenter (h : f X = 0) (σ : A →+* B) :
    (Cube.cell Y).postEX (SFT.forget _) _ σ.toAddMonoidHom (b.cellCenter a h A) =
      b.cellCenter a h B := by
  apply (etOnCube Y r B).injective
  rw [etOnCube_post, cellCenter, cellCenter, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, etCenter, etCenter, ← Sites.Map.contra_comp_apply,
    Sites.Map.comp_id, show σ.toAddMonoidHom.comp (Int.castAddHom A) = Int.castAddHom B by ext; simp]

lemma cellCenter_congr {f' : R₀[X] →+* R} (a' : SFT.CartNat (Sp.map f') Y F)
    (h : f X = 0) (h' : f' X = 0) (e : a.toNat = a'.toNat) :
    b.cellCenter a h A = b.cellCenter a' h' A := by
  have : central a h = central a' h' := by
    unfold central
    generalize_proofs
    congr 2
  rw [cellCenter, cellCenter, etCenter, etCenter, centralMap, centralMap, this]

lemma pull_cellCenter (h : f X = 0) {g : R →+* S} (d : SFT.CartNat (Sp.map g) Z Y) :
    (Cube.along d).pullHet A _ (b.cellCenter a h A) =
      b.cellCenter (spCart d a) (by simp [h]) A := by
  apply (etOnCube Z r A).injective
  rw [etOnCube_pull, cellCenter, cellCenter, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    ← etCenter_comp]

lemma cellCenter_baseChange [CenterExcision]
    {G : Family ι S[X]} {k : R₀[X] →+* S[X]}
    (c : SFT.CartNat (Sp.map k) G F) (hk : X ∣ k X)
    {g : S[X] →+* R} (d : SFT.CartNat (Sp.map g) Y G)
    (h : g X = 0) (h' : (g.comp k) X = 0) :
    b.cellCenter (spCart d c) h' A = (b.baseChange c hk).cellCenter d h A := by
  have hcentr : centralMap (spCart d c) h' = (centerSitesMap c hk).comp (centralMap d h) := by
    erw [centerSitesMap, centralMap, centralMap, ← Sites.Map.comp_assoc, ← topSites.preMap_comp]
    rfl
  rw [cellCenter, cellCenter, etCenter, etCenter, ← restrict_zeta, Sites.Map.contra_restrict, hcentr]

variable [EtCellPBC.{0}] [StrictHenselian R]
    (hp : ∀ i, IsProper (Y.obj i).π) (h : residue R (f X) = 0) (n : ℕ) [NeZero n]

omit [EtCellPBC] [NeZero n] in
lemma etLift_cube (x) :
    b.EtLift a h (etOnCube Y r (ZMod n) x) ↔
      (Cube.along (residueCart Y)).pullHet _ _ x =
        b.cellCenter (spCart (residueCart Y) a) h _ := by
  rw [EtLift, ← etOnCube_pull, cellCenter]
  constructor <;> intro e
  · rw [← e, AddEquiv.symm_apply_apply]
  · rw [e, AddEquiv.apply_symm_apply]

include hp

lemma strict_etLift :
    b.EtLift a h (b.strictClass a h (ZMod n)) := by
  apply strictClass_spec
  obtain ⟨x, hx⟩ := (EtCellPBC.local_ZMod (Cube.isCart_along (residueCart Y)) hp n r).2
    (b.cellCenter (spCart (residueCart Y) a) h _)
  exact ⟨_, (b.etLift_cube a h n x).mpr hx⟩

lemma pull_strictClass (Z : Family ι (ResidueField R))
    (d : SFT.CartNat (Sp.map (residue R)) Z Y) :
    (Cube.along d).pullHet (ZMod n) r ((etOnCube Y r _).symm (b.strictClass a h _)) =
      b.cellCenter (spCart d a) h _ := by
  have e : Sp.map (RingHom.id (ResidueField R)) ≫ Sp.map (residue R) = Sp.map (residue R) := by
    rw [Sp.map_id, Category.id_comp]
  let w := d.factor (residueCart Y) _ e
  have ee : (Cube.along w).comp' (Cube.along (residueCart Y)) _ e = Cube.along d := by
    apply Cell.Along.base_injective
    simp [w, Cube.along_factor_base]
  have ew : w.toNat ≫ (residueCart Y).toNat = d.toNat := by
    rw [← cartNat_comp]; exact Stage.factor_toNat d _ _ e
  have hu := (b.etLift_cube a h n ((etOnCube Y r _).symm (b.strictClass a h _))).mp (by
    rw [AddEquiv.apply_symm_apply]
    exact b.strict_etLift a hp h n)
  rw [← ee, Cell.Along.pullHet_comp', LinearMap.comp_apply, hu, pull_cellCenter]
  refine cellCenter_congr _ _ _ _ _ ?_
  simp only [spCart, cartNat_cast, cartNat_comp]
  rw [← Category.assoc, ew]

end Beacon

namespace Stage
open Beacon
attribute [local instance] gaussFact
attribute [local irreducible] Cell.hcellEX CxSh.god Cell.Along.pullHet cellCenter

variable (S : Stage)
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
variable {n : ℕ}

abbrev eGroup [Algebra ℚ A] (x : A) (n : ℕ) := (S.atPt x).Het (ZMod n) S.r

section

variable [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ D] {x : A} {y : B} {z : D}

abbrev etMove (f : A →+* B) (e : f x = y) (u : S.eGroup x n) : S.eGroup y n :=
  (S.change f e).pullHet (ZMod n) S.r u

lemma etMove_twice (f : A →+* B) (g : B →+* D) (e : f x = y) (d : g y = z)
    (u : S.eGroup x n) :
    S.etMove g d (S.etMove f e u) = S.etMove (g.comp f) (by simp [e, d]) u := by
  rw [etMove, etMove, etMove, ← change_change S f e g d, Cell.Along.pullHet_comp']
  rfl

lemma etMove_same {f g : A →+* B} {e : f x = y} {d : g x = y}
    (h : f = g) (u : S.eGroup x n) : S.etMove f e u = S.etMove g d u := by subst g; rfl

def etZero (A : Type) [CommRing A] [Algebra ℚ A] (n : ℕ) : S.eGroup (0 : A) n :=
  S.beacon.cellCenter (S.ptChartCart (S.at_aff _)) (eval₂_X ..) _

lemma etMove_zero (f : A →+* B) (n : ℕ) :
    S.etMove f (map_zero f) (S.etZero A n) = S.etZero B n := by
  erw [etMove, change, etZero, pull_cellCenter, etZero]
  refine cellCenter_congr _ _ _ _ _ ?_
  apply NatTrans.ext
  funext j
  change ((S.changeCart f (map_zero f)).app j).hom ≫
    ((S.ptChartCart (S.at_aff _)).app j).hom = ((S.ptChartCart (S.at_aff _)).app j).hom
  have := ((S.C.chartCart S.C.aff).app j).pb.mono_fst_of_mono
  rw [← cancel_mono ((S.C.chartCart S.C.aff).app j).hom, Category.assoc]
  erw [SFT.CartNat.factor_hom, SFT.CartNat.factor_hom, SFT.CartNat.factor_hom]

lemma etMove_bijective [EtCellPBC.{0}] [StrictHenselian A] [StrictHenselian B]
    (f : A →+* B) [IsLocalHom f] (e : f x = y) (n : ℕ) [NeZero n] :
    Function.Bijective (S.etMove (n := n) f e) :=
  S.strict_et f e n _

end

variable {p : Nat.Primes} (M : Beacon.Model S.beacon p)
variable {x : A} {y : B} {z : D}

abbrev modelCell (x : A) := Cube.cell (S.modelFiber M x)

lemma proper_model (x : A) (i) : IsProper ((S.modelFiber M x).obj i).π := by
  have := M.projective i
  exact MorphismProperty.of_isPullback
    ((S.toModel M x).app i).pb (IsProjective.isProper _)

abbrev mGroup (x : A) (n : ℕ) := (S.modelCell M x).Het (ZMod n) S.r

def mCart (f : A →+* B) (e : f x = y) :
    SFT.CartNat (Sp.map f) (S.modelFiber M y) (S.modelFiber M x) :=
  (S.toModel M y).factor (S.toModel M x) _ (by rw [← Sp.map_comp, comp_integralAt, e])

lemma mCart_nat (f : A →+* B) (e : f x = y) :
    ((S.mCart M f e).comp (S.toModel M x)).toNat = (S.toModel M y).toNat :=
  factor_toNat (S.toModel M y) (S.toModel M x) _
    (by rw [← Sp.map_comp, comp_integralAt, e])

def mMove (f : A →+* B) (e : f x = y) (u : S.mGroup M x n) : S.mGroup M y n :=
  (Cube.along (S.mCart M f e)).pullHet _ _ u

lemma mMove_bijective [EtCellPBC.{0}] [StrictHenselian A] [StrictHenselian B]
    (f : A →+* B) [IsLocalHom f] (e : f x = y) (n : ℕ) [NeZero n] :
    Function.Bijective (S.mMove (n := n) M f e) :=
  EtCellPBC.local_ZMod (Cube.isCart_along (S.mCart M f e)) (S.proper_model M x) _ _

lemma mMove_same {f g : A →+* B} {e : f x = y} {d : g x = y}
    (h : f = g) (u : S.mGroup M x n) : S.mMove M f e u = S.mMove M g d u := by subst g; rfl

lemma mMove_twice (f : A →+* B) (g : B →+* D) (e : f x = y) (d : g y = z)
    (u : S.mGroup M x n) :
    S.mMove M g d (S.mMove M f e u) = S.mMove M (g.comp f) (by simp [e, d]) u := by
  have eq : (Cube.along (S.mCart M g d)).comp' (Cube.along (S.mCart M f e)) _
      (Sp.map_comp g f).symm = Cube.along (S.mCart M (g.comp f) (by simp [e, d])) := by
    apply (Cube.isCart_along (S.toModel M x)).hom_ext
    simp [mCart, Cube.along_factor_base]
  rw [mMove, mMove, mMove, ← eq, Cell.Along.pullHet_comp']
  rfl

def mZero (A : Type) [CommRing A] (n : ℕ) : S.mGroup M (0 : A) n :=
  M.beacon.cellCenter (S.toModel M _) (integralAt_X _) _

lemma mMove_zero (f : A →+* B) (n : ℕ) :
    S.mMove M f (map_zero f) (S.mZero M A n) = S.mZero M B n := by
  rw [mMove, mZero, pull_cellCenter, mZero]
  refine cellCenter_congr _ _ _ _ _ ?_
  rw [spCart, cartNat_cast]
  exact S.mCart_nat M f _

def mExit [Algebra ℚ B] (f : A →+* B) (e : f x = p.val * y) (u : S.mGroup M x n) :
    S.eGroup y n :=
  (Cube.along (S.modelCartTo M f e)).pullHet _ _ u

lemma mExit_same [Algebra ℚ B] {f g : A →+* B} {e : f x = p.val * y} {d : g x = p.val * y}
    (h : f = g) (u : S.mGroup M x n) :
    S.mExit M f e u = S.mExit M g d u := by subst g; rfl

lemma mExit_zero [CenterExcision] [Algebra ℚ B] (f : A →+* B) (n : ℕ) :
    S.mExit M (y := 0) f (by simp) (S.mZero M A n) = S.etZero B n := by
  rw [mExit, mZero, pull_cellCenter]
  let d := S.ptChartCart (S.at_aff (0 : B))
  trans M.beacon.cellCenter (spCart d M.cart) (by simp) _
  · refine cellCenter_congr _ _ _ _ _ ?_
    rw [spCart, cartNat_cast, S.modelCartTo_comp, spCart, modelCart, cartNat_cast, cartNat_cast]
  rw [cellCenter_baseChange M.beacon M.cart (dvd_scale_X p) d (eval₂_X ..), M.agrees]
  rfl

lemma mExit_mMove [Algebra ℚ D] (f : A →+* B) (g : B →+* D) (e : f x = y)
    (d : g y = p.val * z) (u : S.mGroup M x n) :
    S.mExit M g d (S.mMove M f e u) = S.mExit M (g.comp f) (by simp [e, d]) u := by
  have eq : (Cube.along (S.modelCartTo M g d)).comp' (Cube.along (S.mCart M f e)) _
      (Sp.map_comp g f).symm = Cube.along (S.modelCartTo M (g.comp f) (by simp [e, d])) := by
    apply (Cube.isCart_along (S.toModel M x)).hom_ext
    simp [mCart, modelCartTo, Cube.along_factor_base]
  rw [mExit, mMove, mExit, ← eq, Cell.Along.pullHet_comp']
  rfl

lemma modelCart_base [Algebra ℚ B] (y : B) :
    (Cube.along (S.modelCart M y)).base =
      (S.ptChart (S.at_aff y)).base ≫ (Cube.along M.cart).base := by
  rw [modelCart, Cube.along_cast, Cube.along_comp]
  simp [ptChart]

lemma etMove_mExit [Algebra ℚ B] [Algebra ℚ D] (f : A →+* B) (g : B →+* D)
    (e : f x = p.val * y) (d : g y = z) (u : S.mGroup M x n) :
    S.etMove g d (S.mExit M f e u) = S.mExit M (g.comp f) (by simp [e, d]) u := by
  have ec := congrArg Cell.Along.base (S.change_chart g d (S.at_aff y) (S.at_aff z))
  simp only [Cell.Along.comp'_base] at ec
  have eq : (S.change g d).comp' (Cube.along (S.modelCartTo M f e)) _
      (Sp.map_comp g f).symm = Cube.along (S.modelCartTo M (g.comp f) (by simp [e, d])) := by
    apply (Cube.isCart_along (S.toModel M x)).hom_ext
    simp only [modelCartTo, Cell.Along.comp'_base, Category.assoc, Cube.along_factor_base,
      modelCart_base, ← ec]
  rw [etMove, mExit, mExit, ← eq, Cell.Along.pullHet_comp']
  rfl

/-! Gauss projection. -/

open Deep

local instance gaussStrict (p : Nat.Primes) : StrictHenselian (gaussRing p) :=
  strictHenselian_val _

lemma residue_s (p : Nat.Primes) : residue _ (gaussS p) = 0 := by
  simpa only [integralAt_X] using residue_gauss p

def mGauss (n : ℕ) : S.mGroup M (gaussS p) n :=
  (etOnCube _ _ _).symm
    (M.beacon.strictClass (S.toModel M _) (residue_gauss p) _)

lemma gaussClass_eq (n : ℕ) :
    S.gaussClass M (ZMod n) = S.mExit M (gaussIncl p) (gaussIncl_s p) (S.mGauss M n) := by
  apply (etOnCube (S.fibers (PX.Xc p.val)) S.r _).injective
  rw [gaussClass, mExit, mGauss, etOnCube_pull, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

variable [EtCellPBC.{0}]

lemma mGauss_residue (n : ℕ) [NeZero n] :
    S.mMove M (residue _) (residue_s p) (S.mGauss M n) = S.mZero M _ n := by
  rw [mMove, mGauss, pull_strictClass _ _ (S.proper_model M _), mZero]
  refine cellCenter_congr _ _ _ _ _ ?_
  rw [spCart, cartNat_cast]
  exact S.mCart_nat M _ _

lemma mGauss_post {m n : ℕ} [NeZero n] [NeZero m] (f : ZMod n →+* ZMod m) :
    (S.modelCell M (gaussS p)).postEX (SFT.forget _) _ f.toAddMonoidHom (S.mGauss M n) =
      S.mGauss M m := by
  apply (S.mMove_bijective M (residue _) (residue_s p) m).1
  rw [mGauss_residue, mMove, ← Cell.Along.postEX_pullHet, ← mMove, mGauss_residue,
    mZero, post_cellCenter]
  rfl

lemma gaussClass_post {m n : ℕ} [NeZero n] [NeZero m] (f : ZMod n →+* ZMod m) :
    (S.atPt (PX.Xc p.val)).postEX (SFT.forget _) _ f.toAddMonoidHom (S.gaussClass M (ZMod n)) =
      S.gaussClass M (ZMod m) := by
  rw [gaussClass_eq, gaussClass_eq, mExit, Cell.Along.postEX_pullHet, mGauss_post]
  rfl

theorem GaussProjection.assemblyStep : GaussProjection := by
  constructor
  intro S p M
  apply gaussET_proj_of_exists
  exact ⟨⟨fun n => S.gaussClass M (ZMod (p.val ^ n)),
    fun {m n} h => S.gaussClass_post M (ZMod.castHom (pow_dvd_pow _ h) _)⟩, fun _ => rfl⟩

end Stage
end OAI.NumberTheory.Transcendence.MumfordTate.M

namespace OAI.NumberTheory.Transcendence

open scoped PowerSeries

local instance localConstant {A : Type} [CommRing A] :
    IsLocalHom (PowerSeries.constantCoeff (R := A)) :=
  ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.mpr⟩

local instance StrictHenselian.power (A : Type) [CommRing A] [StrictHenselian A] :
    StrictHenselian A⟦X⟧ := by
  let π := PowerSeries.constantCoeff (R := A)
  apply StrictHenselian.of_lift_simple ((residue A).comp π)
  intro p hp a ha ha'
  obtain ⟨b, h₁, h₂⟩ := ((HenselianLocalRing.TFAE A).out 1 3 rfl rfl).mp
    (inferInstance : HenselianLocalRing A) (residue A) residue_surjective
    (p.map π) (hp.map _) a (by rwa [eval₂_map]) (by rwa [derivative_map, eval₂_map])
  let c := PowerSeries.C b
  have he : π c = b := PowerSeries.constantCoeff_C _
  let I : Ideal A⟦X⟧ := Ideal.span {PowerSeries.X}
  have hi (x) : x ∈ I ↔ π x = 0 := Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
  have hr : p.eval c ∈ I := by
    rw [hi, ← eval₂_at_apply, he, ← eval_map]
    exact h₁
  have hu : IsUnit (p.derivative.eval c) := by
    apply IsUnit.of_map ((residue A).comp π)
    rwa [← eval₂_at_apply, RingHom.comp_apply, he, h₂, isUnit_iff_ne_zero]
  obtain ⟨d, hd, hdc⟩ := HenselianRing.is_henselian (I := I) p hp c hr (hu.map _)
  rw [hi, map_sub, he, sub_eq_zero] at hdc
  exact ⟨d, hd, by rw [RingHom.comp_apply, hdc, h₂]⟩

namespace MumfordTate.M.Stage

attribute [local irreducible] CxSh.god Cell.Along.pullHet

open LaurentSeries

variable (S : Stage) {K L : Type} [Field K] [Field L]

abbrev powerIn (K : Type) [Field K] := algebraMap K⟦X⟧ K⸨X⸩

abbrev XX (K : Type) [Field K] : K⸨X⸩ := HahnSeries.single 1 1

lemma powerIn_X : powerIn K PowerSeries.X = XX K := by
  exact HahnSeries.ofPowerSeries_X ..

lemma map_XX (φ : K →+* L) : mapHom φ (XX K) = XX L := by
  rw [XX, mapHom_single, map_one]

variable [CharZero K] [CharZero L]

abbrev laurier (K : Type) [Field K] [CharZero K] := mapHom (algebraMap ℚ K)

lemma on_XX : S.On (XX K) := by
  have := S.on_t.map ((laurier K).comp (algebraMap S.R ℚ⸨X⸩))
  rwa [RingHom.comp_apply, S.C.line.cusp_t, map_XX] at this

lemma ev_XX :
    (laurier K).comp (algebraMap S.R ℚ⸨X⸩) = S.ev (XX K) S.on_XX :=
  Deep.PX.line_ext S.C.line (by rw [RingHom.comp_apply, S.C.line.cusp_t, map_XX, ev_t])

variable [EtCellPBC.{0}] [IsAlgClosed K] [IsAlgClosed L]
variable {n : ℕ} [NeZero n]

variable (K n) in
lemma etDisk_exists :
    ∃! x, S.etMove (x := PowerSeries.X (R := K)) (y := (0 : K))
      PowerSeries.constantCoeff PowerSeries.constantCoeff_X x = S.etZero K n :=
  (S.etMove_bijective (x := PowerSeries.X (R := K)) (y := (0 : K))
      PowerSeries.constantCoeff PowerSeries.constantCoeff_X n).existsUnique (S.etZero K n)

variable (K n) in
def etDisk : S.eGroup (PowerSeries.X (R := K)) n :=
  (S.etDisk_exists K n).exists.choose

lemma etDisk_zero :
    S.etMove (x := PowerSeries.X (R := K)) (y := (0 : K))
      PowerSeries.constantCoeff PowerSeries.constantCoeff_X (S.etDisk K n) =
      S.etZero K n :=
  (S.etDisk_exists K n).exists.choose_spec

lemma eq_etDisk {u : S.eGroup (PowerSeries.X (R := K)) n}
    (h : S.etMove (x := PowerSeries.X (R := K)) (y := (0 : K))
      PowerSeries.constantCoeff PowerSeries.constantCoeff_X u = S.etZero K n) :
    u = S.etDisk K n :=
  (S.etDisk_exists K n).unique h S.etDisk_zero

lemma etDisk_move (φ : K →+* L) :
    S.etMove (PowerSeries.map φ) (PowerSeries.map_X φ) (S.etDisk K n) =
      S.etDisk L n := by
  apply S.eq_etDisk
  rw [← S.etMove_zero φ, ← etDisk_zero, etMove_twice, etMove_twice]
  apply S.etMove_same
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply]
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using PowerSeries.coeff_map φ 0 x

variable (K n) in
def etLaurent : S.eGroup (XX K) n :=
  S.etMove (powerIn K) powerIn_X (S.etDisk K n)

lemma etLaurent_move (φ : K →+* L) :
    S.etMove (mapHom φ) (map_XX φ) (S.etLaurent K n) = S.etLaurent L n := by
  rw [etLaurent, etLaurent, ← S.etDisk_move φ, etMove_twice, etMove_twice]
  exact S.etMove_same (RingHom.ext fun x => mapHom_coe _ x) _

variable (n) in
def standardSeed : S.EtSeed n where
  K := (↥qbar)⸨X⸩
  x := XX _
  on := S.on_XX
  i := laurier _
  comm := DFunLike.congr_fun S.ev_XX
  y := S.etLaurent _ _

variable {S}

/-- A formal scalar expansion, characterized by evaluation at the formal marker. -/
def FormalScalar (f : S.EtScalar n) (s : ℚ⸨X⸩) : Prop :=
  (S.standardSeed n).i s =
    f.val _ (S.standardSeed n).on (S.standardSeed n).y

lemma scalar_laurent_map (f : S.EtScalar n) (φ : K →+* L) :
    mapHom φ (f.val _ S.on_XX (S.etLaurent K n)) =
      f.val _ S.on_XX (S.etLaurent L n) := by
  rw [f.natural S.on_XX S.on_XX _ (map_XX _), ← etMove, etLaurent_move]

lemma exists_formalScalar (f : S.EtScalar n) : ∃ s, FormalScalar f s := by
  suffices f.val _ S.on_XX (S.etLaurent (↥qbar) n) ∈
      Set.range (laurier (↥qbar)) from this
  exact mem_range_mapHom.mpr fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => by
    have h := congrArg (fun z => z.coeff i) (scalar_laurent_map f σ.toAlgHom.toRingHom)
    rw [coeff_mapHom] at h
    exact h

lemma FormalScalar.agree {f : S.EtScalar n} {s : ℚ⸨X⸩} (h : FormalScalar f s) :
    laurier K s = f.val _ S.on_XX (S.etLaurent K n) := by
  let g : ↥qbar →ₐ[ℚ] K := IsAlgClosed.lift
  change laurier (↥qbar) s = f.val _ S.on_XX (S.etLaurent _ n) at h
  rw [← scalar_laurent_map f g.toRingHom, ← h]
  dsimp only [laurier]
  rw [← mapHom_comp, Subsingleton.elim (g.toRingHom.comp _) (algebraMap ℚ K)]

end MumfordTate.M.Stage
end OAI.NumberTheory.Transcendence

/-! Clearing denominator of a scalar evaluation in a test ring. -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

variable {S : Stage} {n : ℕ}
attribute [local irreducible] CxSh.god Cell.Along.pullHet

variable (f : S.EtScalar n) {R : Type} [CommRing R] {t : R}

/-- Clear in a ℚ-algebra base, assuming ordinariness after inverting t. -/
lemma EtScalar.clear [Algebra ℚ R] (u : S.eGroup t n)
    (h : S.On (algebraMap R (Localization.Away t) t)) :
    ∃ (k : ℕ) (b : R), ∀ {A : Type} [CommRing A] [Algebra ℚ A]
      (j : R →+* A) (x : A) (e : j t = x) (hx : S.On x),
      f.val _ hx (S.etMove j e u) * x ^ k = j b := by
  let i := algebraMap R (Localization.Away t)
  obtain ⟨⟨b, _, k, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers t)
    (f.val (i t) h (S.etMove i rfl u))
  change _ * i (t ^ k) = i b at hb
  refine ⟨k, b, ?_⟩
  intro A _ _ j x e hx
  let l : Localization.Away t →+* A := IsLocalization.Away.lift t (e.symm ▸ hx.isUnit : IsUnit (j t))
  have el (r) : l (i r) = j r := IsLocalization.Away.lift_eq ..
  have eu : S.etMove j e u = S.etMove l ((el t).trans e) (S.etMove i rfl u) := by
    rw [etMove_twice]
    exact (S.etMove_same (RingHom.ext el) _).symm
  rw [← el b, ← hb, map_mul, el, map_pow, e, eu,
    f.natural h hx _ ((el t).trans e)]

/-- Clear in an integral base. -/
lemma EtScalar.clearModel {p : Nat.Primes} (M : Beacon.Model S.beacon p) (u : S.mGroup M t n)
    {Q : ℤ[X]} (hs : S.C.d = X * (Q.map (algebraMap ℤ ℚ)).comp (Polynomial.C (p.val : ℚ) * X))
    (hQ : IsUnit (integralAt t Q)) :
    ∃ (k : ℕ) (d : ℤ), d ≠ 0 ∧ ∃ b : R, ∀ {A : Type} [CommRing A] [Algebra ℚ A]
      (j : R →+* A) (x : A) (e : j t = p.val * x) (hx : S.On x),
      f.val _ hx (S.mExit M j e u) * (x ^ k * d) = j b := by
  let D : Submonoid R := {
    carrier := {a | ∃ (k : ℕ) (d : ℤ), d ≠ 0 ∧ a = t^k * d}
    one_mem' := ⟨0,1,by simp,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨k,d,h,rfl⟩ ⟨k',d',h',rfl⟩
      exact ⟨k+k', d*d', mul_ne_zero h h', by rw [pow_add, Int.cast_mul]; exact mul_mul_mul_comm ..⟩
  }
  let L := Localization D
  let i := algebraMap R L
  have hd (d : ℤ) (h : d ≠ 0) : IsUnit (d : L) := by
    rw [← map_intCast i]
    exact IsLocalization.map_units L (⟨_,0,d,h,by simp⟩ : D)
  let : Algebra ℚ L :=
    (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom L)
      (fun d => hd _ (nonZeroDivisors.coe_ne_zero d))).toAlgebra
  have ht : IsUnit (i t) := IsLocalization.map_units L (⟨_,1,1,by simp,by simp⟩ : D)
  have hp {A : Type} [CommRing A] [Algebra ℚ A] : IsUnit (p.val : A) := by
    rw [← map_natCast (algebraMap ℚ A)]
    exact (show (p.val : ℚ) ≠ 0 by exact_mod_cast p.prop.ne_zero).isUnit.map _
  obtain ⟨y, ey⟩ : ∃ y : L, i t = p.val * y := hp.dvd
  have hy : S.On y := by
    have hy : IsUnit y := isUnit_of_mul_isUnit_right (show IsUnit ((p.val:L) * y) by rwa [← ey])
    rw [On, hs, eval₂_mul, eval₂_X, eval₂_comp, eval₂_mul, eval₂_X, eval₂_C, map_natCast, eval₂_map]
    refine hy.mul ?_
    rw [Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (Int.castRingHom L)]
    change IsUnit (integralAt (p.val * y) Q)
    rw [← ey, ← comp_integralAt]
    exact hQ.map i
  obtain ⟨⟨b, _, k, d, nd, rfl⟩, hb⟩ := IsLocalization.surj D (f.val y hy (S.mExit M i ey u))
  change _ * i (t ^ k * d) = i b at hb
  refine ⟨k, (p.val:ℤ)^k * d,
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)) nd, b, ?_⟩
  intro A _ _ j x e hx
  have hD : ∀ a : D, IsUnit (j a) := by
    rintro ⟨_,k',d',h,rfl⟩
    simp only [map_mul, map_pow, e, map_intCast]
    refine ((hp.mul hx.isUnit).pow _).mul ?_
    rw [← map_intCast (algebraMap ℚ A)]
    exact (show (d':ℚ) ≠ 0 by exact_mod_cast h).isUnit.map _
  let l : L →+* A := IsLocalization.lift hD
  have el (r) : l (i r) = j r := IsLocalization.lift_eq ..
  have ex : l y = x := by
    apply (hp (A := A)).mul_left_cancel
    rw [← e, ← el t, ey, map_mul, map_natCast]
  have eu : S.mExit M j e u = S.etMove l ex (S.mExit M i ey u) := by
    rw [etMove_mExit]
    exact (S.mExit_same M (RingHom.ext el) _).symm
  rw [← el b, ← hb, map_mul, el, map_mul, map_pow, e, eu, f.natural hy hx _ ex, map_intCast,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow, ← mul_assoc (x ^ k),
    mul_comm (x ^ k)]

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
