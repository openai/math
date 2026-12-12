module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkEtZero
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Transport
import OAI.NumberTheory.Transcendence.Deep.Gauss.Laurent
import OAI.NumberTheory.Transcendence.Deep.Gauss.Overfield
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt

/-!
# Marking étale classes

Bookkeeping functor: for points f : R[X] → A, take étale cohomology of
the fiber cell, functorial in changes A → B etc. When f X = 0, there's the
central class.

An inlay of a finite étale cover is a natural rule on the ordinary line
assigning a sheet to such a class.

Code adapts `MumfordTate.M.Mark.EtZero`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
open Premeasurement Cell
open scoped Polynomial

variable {n : ℕ}

namespace Inlay
open MumfordTate.M Beacon

variable {R R' : Type} [CommRing R] [CommRing R']
variable (F : Cube (Fin n) ⥤ SchFT R[X])
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

abbrev thing (f : R[X] →+* A) :=
  SFT.baseChangeDiag F (Sp.map f)

abbrev toFam (f : R[X] →+* A) :=
  SFT.cartNat F (Sp.map f)

abbrev cell (f : R[X] →+* A) :=
  Cube.cell (thing F f)

/-- Fiber functor. -/
abbrev H (r m : ℕ) (f : R[X] →+* A) := (cell F f).Het (ZMod m) r

variable {f : R[X] →+* A} {g : R[X] →+* B} {h : R[X] →+* D}

def bridge (φ : A →+* B) (e : φ.comp f = g) :=
  (toFam F g).factor (toFam F f) (Sp.map φ) (by rw [← Sp.map_comp, e])

variable {F} {r m : ℕ}

def move (φ : A →+* B) (e : φ.comp f = g) (a : H F r m f) : H F r m g :=
  (Cube.along (bridge F φ e)).pullHet _ _ a

lemma bridge_base (φ : A →+* B) (e : φ.comp f = g) :
    (Cube.along (bridge F φ e)).base ≫ (Cube.along (toFam F f)).base =
      (Cube.along (toFam F g)).base :=
  Cube.along_factor_base ..

lemma move_congr {φ φ' : A →+* B} {e : φ.comp f = g} {e' : φ'.comp f = g}
    (h : φ = φ') (a : H F r m f) : move φ e a = move φ' e' a := by subst φ'; rfl

lemma move_twice (φ : A →+* B) (ψ : B →+* D)
    (e : φ.comp f = g) (e' : ψ.comp g = h) (a : H F r m f) :
    move ψ e' (move φ e a) = move (ψ.comp φ) (by rw [RingHom.comp_assoc, e, e']) a := by
  have eq : (Cube.along (bridge F ψ e')).comp' (Cube.along (bridge F φ e)) _
      (Sp.map_comp ψ φ).symm =
      Cube.along (bridge F (ψ.comp φ) (by rw [RingHom.comp_assoc, e, e'])) := by
    apply (Cube.isCart_along (toFam F f)).hom_ext
    simp [bridge_base]
  rw [move, move, move, ← eq, Along.pullHet_comp']
  rfl

lemma proper_thing (hp : ∀ i, IsProjective (F.obj i).π) (f : R[X] →+* A) (i) :
    IsProper ((thing F f).obj i).π :=
  have : IsProjective ((thing F f).obj i).π :=
    IsProjective.of_isPullback ((toFam F f).app i).pb (hp i)
  IsProjective.isProper _

lemma move_bijective [EtCellPBC.{0}] [StrictHenselian A] [StrictHenselian B]
    (hp : ∀ i, IsProjective (F.obj i).π)
    (φ : A →+* B) [IsLocalHom φ] (e : φ.comp f = g) (r m : ℕ) [NeZero m] :
    Function.Bijective (move φ e : H F r m f → _) :=
  EtCellPBC.local_ZMod (Cube.isCart_along (bridge F φ e)) (proper_thing hp f) _ _

def center (b : Beacon F r) (hf : f .X = 0) (m : ℕ) : H F r m f :=
  b.cellCenter (toFam F f) hf _

lemma move_center (b : Beacon F r) (φ : A →+* B) (e : φ.comp f = g)
    (hf : f .X = 0) (m : ℕ) :
    move φ e (center b hf m) = center b (by rw [← e]; simp [hf]) m := by
  rw [move, center, pull_cellCenter, center]
  refine cellCenter_congr _ _ _ _ _ ?_
  rw [spCart, cartNat_cast]
  exact Stage.factor_toNat ..

/-! ## Move from model to scene -/

variable {G : Cube (Fin n) ⥤ SchFT R'[X]}
variable {u : R[X] →+* R'[X]} (c : SFT.CartNat (Sp.map u) G F)
variable {g' : R'[X] →+* B} {h' : R'[X] →+* D}

def foreign (φ : A →+* B) (e : φ.comp f = g'.comp u) :=
  (spCart (toFam G g') c).factor (toFam F f) (Sp.map φ) (by rw [← Sp.map_comp, e])

lemma foreign_base (φ : A →+* B) (e : φ.comp f = g'.comp u) :
    (Cube.along (foreign c φ e)).base ≫ (Cube.along (toFam F f)).base =
      (Cube.along (toFam G g')).base ≫ (Cube.along c).base := by
  rw [foreign, Cube.along_factor_base]
  rw [spCart, Cube.along_cast, Cube.along_comp]
  simp

def send (φ : A →+* B) (e : φ.comp f = g'.comp u) (a : H F r m f) : H G r m g' :=
  (Cube.along (foreign c φ e)).pullHet _ _ a

lemma send_congr {φ φ' : A →+* B} {e : φ.comp f = g'.comp u} {e' : φ'.comp f = g'.comp u}
    (h : φ = φ') (a : H F r m f) : send c φ e a = send c φ' e' a := by subst φ'; rfl

lemma send_move (φ : A →+* B) (ψ : B →+* D)
    (e : φ.comp f = g) (e' : ψ.comp g = h'.comp u) (a : H F r m f) :
    send c ψ e' (move φ e a) = send c (ψ.comp φ) (by rw [RingHom.comp_assoc,e,e']) a := by
  have eq : (Cube.along (foreign c ψ e')).comp' (Cube.along (bridge F φ e)) _
      (Sp.map_comp ψ φ).symm = Cube.along (foreign c (ψ.comp φ)
        (by rw [RingHom.comp_assoc,e,e'])) := by
    apply (Cube.isCart_along (toFam F f)).hom_ext
    simp [bridge_base,foreign_base]
  rw [send, move, send, ← eq, Along.pullHet_comp']
  rfl

lemma move_send (φ : A →+* B) (ψ : B →+* D)
    (e : φ.comp f = g'.comp u) (e' : ψ.comp g' = h') (a : H F r m f) :
    move ψ e' (send c φ e a) =
      send c (ψ.comp φ) (by rw [RingHom.comp_assoc,e,← RingHom.comp_assoc,e']) a := by
  have eq : (Cube.along (bridge G ψ e')).comp' (Cube.along (foreign c φ e)) _
      (Sp.map_comp ψ φ).symm = Cube.along (foreign c (ψ.comp φ)
        (by rw [RingHom.comp_assoc,e,← RingHom.comp_assoc,e'])) := by
    apply (Cube.isCart_along (toFam F f)).hom_ext
    rw [Along.comp'_base, Category.assoc, foreign_base, foreign_base, ← Category.assoc,
      bridge_base]
  rw [move, send, send, ← eq, Along.pullHet_comp']
  rfl

lemma send_center [CenterExcision] (b : Beacon F r)
    (hu : Polynomial.X ∣ u .X)
    (φ : A →+* B) (e : φ.comp f = g'.comp u)
    (hf : f .X = 0) (hg : g' .X = 0) (m : ℕ) :
    send c φ e (center b hf m) = center (b.baseChange c hu) hg m := by
  rw [send, center, pull_cellCenter, center,
    ← cellCenter_baseChange _ _ _ _ _ (by rw [← e]; simp [hf])]
  refine cellCenter_congr _ _ _ _ _ ?_
  rw [spCart, cartNat_cast]
  exact Stage.factor_toNat ..

end Inlay

open Inlay

variable {k : Type} [Field k] {r : ℕ} (S : Scene n r k)
variable {A B : Type} [CommRing A] [CommRing B]

/-- Lifting an ordinary parameter to the coordinate ring of the line. -/
def ordin {f : k[X] →+* A} (hf : IsUnit (f S.d)) : S.line.R →+* A :=
  IsLocalization.Away.lift _ hf

lemma ordin_comp {f : k[X] →+* A} (hf : IsUnit (f S.d)) :
    (ordin S hf).comp (algebraMap k[X] S.line.R) = f :=
  DFunLike.ext _ _ (IsLocalization.Away.lift_eq _ hf)

lemma comp_ordin {f : k[X] →+* A} {g : k[X] →+* B} (φ : A →+* B) (e : φ.comp f = g)
    (hf : IsUnit (f S.d)) (hg : IsUnit (g S.d)) :
    φ.comp (ordin S hf) = ordin S hg := by
  apply IsLocalization.ringHom_ext (Submonoid.powers S.d)
  rw [RingHom.comp_assoc, ordin_comp, ordin_comp, e]

structure Inlay (M : Type) [CommRing M] [Algebra S.line.R M] (m : ℕ) where
  val {A : Type} [CommRing A] {f : k[X] →+* A}
    (hf : IsUnit (f S.d)) : H S.F r m f → Sol (ordin S hf) M
  natural {A B : Type} [CommRing A] [CommRing B]
    {f : k[X] →+* A} {g : k[X] →+* B}
    (hf : IsUnit (f S.d)) (hg : IsUnit (g S.d))
    (φ : A →+* B) (e : φ.comp f = g)
    (a y) : val hg (move φ e a) y = φ (val hf a y)

variable {S} {M : Type} [CommRing M] [Algebra S.line.R M] {m : ℕ}

/-- Clearing with a parameter u, if this gets us to the ordinary locus. -/
lemma Inlay.clear (I : Inlay S M m) {f : k[X] →+* A} (a : H S.F r m f)
    (u : A) (hu : IsUnit (algebraMap A (Localization.Away u) (f S.d))) (y : M) :
    ∃ (x : A) (l : ℕ), ∀ {B : Type} [CommRing B] (φ : A →+* B), IsUnit (φ u) →
      ∀ {g : k[X] →+* B} (e : φ.comp f = g) (hg : IsUnit (g S.d)),
        I.val hg (move φ e a) y * φ u ^ l = φ x := by
  let j := algebraMap A (Localization.Away u)
  change IsUnit ((j.comp f) S.d) at hu
  obtain ⟨⟨x, _, l, rfl⟩,h⟩ :=
    IsLocalization.surj (Submonoid.powers u) (I.val hu (move j rfl a) y)
  refine ⟨x,l,?_⟩
  change _ * j (u ^ l) = j x at h
  intro B _ φ hφ g e hg
  let ψ : Localization.Away u →+* B := IsLocalization.Away.lift _ hφ
  have z : ψ.comp j = φ := DFunLike.ext _ _ (IsLocalization.Away.lift_eq _ hφ)
  clear_value ψ
  subst φ
  rw [← move_twice _ _ rfl (RingHom.comp_assoc _ _ _ ▸ e), I.natural hu,
    RingHom.comp_apply, ← map_pow, ← map_mul, ← map_pow, h]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

end
end

/-!
# Cusp postcard by formal marking

Uniquely lift central classes over the formal disk and evaluate inlays.
Get Laurent series over k. Code adapts `MumfordTate.M.Mark.EtZero`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Inlay
open Premeasurement Curves LaurentSeries
open MumfordTate.M.Stage (powerIn powerIn_X XX)
open scoped Polynomial PowerSeries

variable {n r : ℕ}
variable {k K L : Type} [Field k] [Field K] [Field L]
variable (S : Scene n r k)

variable (s : k →+* K)

/-- The disk and punctured disk. -/
def disk : k[X] →+* K⟦X⟧ :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp s) .X

def punct : k[X] →+* K⸨X⸩ := (powerIn K).comp (disk s)

lemma disk_X : disk s .X = .X := Polynomial.eval₂_X ..
lemma punct_X : punct s .X = XX K := by rw [punct, RingHom.comp_apply, disk_X, powerIn_X]

lemma roundTrip :
    ((mapHom s).comp (algebraMap S.line.R k⸨X⸩)).comp (algebraMap k[X] S.line.R) =
      punct s := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [punct,disk]
    rw [show Polynomial.C x = algebraMap k k[X] x from rfl,
      ← IsScalarTower.algebraMap_apply k k[X] S.line.R, S.line.cusp_const]
    exact mapHom_single ..
  · rw [punct_X]
    change mapHom s (algebraMap S.line.R k⸨X⸩ S.line.t) = _
    rw [S.line.cusp_t, MumfordTate.M.Stage.map_XX]

lemma in_disk : IsUnit (punct s S.d) := by
  rw [← roundTrip S s]
  exact S.line.d_unit.map ((mapHom s).comp (algebraMap S.line.R k⸨X⸩))

lemma ordin_disk :
    ordin S (in_disk S s) = (mapHom s).comp (algebraMap S.line.R k⸨X⸩) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers S.d)
  rw [ordin_comp, roundTrip]

abbrev zeroPt := Polynomial.eval₂RingHom s 0

lemma disk_zero : PowerSeries.constantCoeff.comp (disk s) = zeroPt s := by
  ext <;> simp [disk,zeroPt]

variable {s}

lemma disk_map {t : k →+* L} (φ : K →+* L) (e : φ.comp s = t) :
    (PowerSeries.map φ).comp (disk s) = disk t := by
  subst t
  ext <;> simp [disk]

lemma punct_map {t : k →+* L} (φ : K →+* L) (e : φ.comp s = t) :
    (mapHom φ).comp (punct s) = punct t := by
  rw [punct, punct, ← disk_map φ e, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  exact DFunLike.ext _ _ (mapHom_coe φ)

attribute [local instance] localConstant StrictHenselian.power
attribute [local irreducible] CxSh.god Cell.Along.pullHet

variable [EtCellPBC.{0}] [IsAlgClosed K] [IsAlgClosed L]
variable (m : ℕ) [NeZero m]

variable (s)

lemma core_exists :
    ∃! a : H S.F r m (disk s), move PowerSeries.constantCoeff (disk_zero s) a =
      center S.beacon (Polynomial.eval₂_X ..) m :=
  (move_bijective S.projective _ _ r m).existsUnique _

def core : H S.F r m (disk s) := (core_exists S s m).exists.choose

def halo : H S.F r m (punct s) := move (powerIn K) rfl (core S s m)

lemma core_move :
    move PowerSeries.constantCoeff (disk_zero s) (core S s m) =
      center S.beacon (Polynomial.eval₂_X ..) m :=
  (core_exists S s m).exists.choose_spec

lemma core_unique {a : H S.F r m (disk s)}
    (ha : move PowerSeries.constantCoeff (disk_zero s) a =
      center S.beacon (Polynomial.eval₂_X ..) m) :
    a = core S s m :=
  (core_exists S s m).unique ha (core_move ..)

variable {s}

lemma core_map {t : k →+* L} (φ : K →+* L) (e : φ.comp s = t) :
    move (PowerSeries.map φ) (disk_map φ e) (core S s m) = core S t m := by
  have e' : φ.comp (zeroPt s) = zeroPt t := by
    subst t
    ext <;> simp [zeroPt]
  apply core_unique
  rw [← move_center _ φ e' (Polynomial.eval₂_X ..), ← core_move, move_twice, move_twice]
  apply move_congr
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply]
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using PowerSeries.coeff_map φ 0 x

lemma halo_map {t : k →+* L} (φ : K →+* L) (e : φ.comp s = t) :
    move (mapHom φ) (punct_map φ e) (halo S s m) = halo S t m := by
  erw [halo, halo, ← core_map S m φ e, move_twice, move_twice]
  exact move_congr (RingHom.ext fun _ => mapHom_coe φ _) _

variable {S m} {M : Type} [CommRing M] [Algebra S.line.R M] (I : Inlay S M m)

def mail (s : k →+* K) := I.val (in_disk S s) (halo S s m)

lemma mail_map {t : k →+* L} (φ : K →+* L) (e : φ.comp s = t) (y) :
    mapHom φ (I.mail s y) = I.mail t y := by
  rw [mail, mail, ← I.natural _ _ _ (punct_map φ e), halo_map S m φ e]

variable [CharZero k]

local notation "ι" => algebraMap k (AlgebraicClosure k)

lemma postcard_exists :
    ∃ t : Sol (algebraMap S.line.R k⸨X⸩) M, ∀ y, mapHom ι (t y) = I.mail ι y := by
  have h (y) : I.mail ι y ∈ Set.range (mapHom ι) :=
    mem_range_mapHom.mpr fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => by
      have e : σ.toAlgHom.toRingHom.comp ι = ι := DFunLike.ext _ _ σ.commutes
      have z := congrArg (fun v => v.coeff i) (I.mail_map _ e y)
      rw [coeff_mapHom] at z
      exact z
  choose t ht using h
  exact ⟨{
    toFun := t
    map_one' := (mapHom ι).injective (by simp [ht])
    map_mul' a b := (mapHom ι).injective (by simp [ht])
    map_zero' := (mapHom ι).injective (by simp [ht])
    map_add' a b := (mapHom ι).injective (by simp [ht])
    commutes' r := (mapHom ι).injective <| (ht _).trans <|
      (I.mail ι).commutes r |>.trans (DFunLike.congr_fun (ordin_disk S ι) r)
  }, ht⟩

def postcard := I.postcard_exists.choose

lemma postcard_agree (s : k →+* K) (y) :
    mapHom s (I.postcard y) = I.mail s y := by
  let := s.toAlgebra
  let φ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have e : φ.toRingHom.comp ι = s := DFunLike.ext _ _ φ.commutes
  rw [← I.mail_map _ e, ← I.postcard_exists.choose_spec y, ← mapHom_comp, e]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Inlay

end
end

/-!
# Local bounds on postcards

Use an integral beacon model at a given place to get a bound at that
place, accounting for rescaling. Namely, the postcard scalar is the
restriction from a ring T of bounded-coefficient Laurent series.
The étale class over T comes from a disk over the valuation ring;
we have its integral-model marking by proper base change.
Compare `MumfordTate.M.Mark.ScalarLocal`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Inlay
open Premeasurement Deep LaurentSeries
open MumfordTate.M.Stage (powerIn powerIn_X XX)
open scoped Polynomial PowerSeries

variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable (u : Kˣ)

open Arith.Local

local notation "V" => integers K
local notation "ι" => algebraMap V K

def pouch : Subalgebra K K⸨X⸩ :=
  (Gauss.boundedLaurent (NormedField.toAbsoluteValue K)
    IsUltrametricDist.norm_add_le_max).comap (rescale u)

lemma single_mem (i) (x) : HahnSeries.single i x ∈ pouch u := by
  change LaurentBounded _ (rescale u _)
  rw [rescale_single]
  exact .single ..

def infl : (V)⟦X⟧ →+* K⟦X⟧ :=
  (PowerSeries.rescale ((u⁻¹ : Kˣ) : K)).comp (PowerSeries.map ι)

lemma infl_eq (x) :
    rescale u (infl u x) = PowerSeries.map ι x := by
  change rescale u (PowerSeries.rescale ((u⁻¹ : Kˣ) : K) _) = _
  rw [← rescale_coe, ← rescale_mul, mul_inv_cancel, rescale_one]

lemma infl_mem (x) : (infl u x : K⸨X⸩) ∈ pouch u := by
  change LaurentBounded _ (rescale u _)
  rw [infl_eq, laurentBounded_coe_iff]
  exact ⟨1,fun n => by rw [PowerSeries.coeff_map]; exact (PowerSeries.coeff n x).prop⟩

def insertDisk : (V)⟦X⟧ →+* pouch u :=
  ((powerIn K).comp (infl u)).codRestrict _ (infl_mem u)

lemma cc_infl :
    PowerSeries.constantCoeff.comp (infl u) = (ι).comp PowerSeries.constantCoeff := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, infl,
    PowerSeries.coeff_rescale, PowerSeries.coeff_map, pow_zero, one_mul]

variable {k : Type} [Field k]
variable (s : k →+* K)

/-- Cusp point taking values in bounded series. -/
def narrow : k[X] →+* pouch u :=
  Polynomial.eval₂RingHom ((algebraMap K (pouch u)).comp s)
    ⟨XX K,single_mem u 1 1⟩

lemma narrow_point : (pouch u).val.toRingHom.comp (narrow u s) = punct s := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [narrow,punct,disk]
    rfl
  · rw [punct_X, RingHom.comp_apply, narrow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rfl

omit [IsUltrametricDist K] in
lemma disk_coeff (p : k[X]) (j) :
    PowerSeries.coeff j (disk s p) = s (p.coeff j) := by
  have e : disk s = Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom s) := by
    ext <;> simp [disk]
  rw [e, RingHom.comp_apply]
  exact (Polynomial.coeff_coe (p.map s) j).trans (Polynomial.coeff_map ..)

lemma narrow_unit {n r : ℕ} (S : Scene n r k)
    (hd : ∀ j, ‖s (S.d.coeff (j+1)) * (u : K)^j‖ ≤ 1) :
    IsUnit (narrow u s S.d) := by
  let h : (V)⟦X⟧ := PowerSeries.mk fun j => ⟨_,hd j⟩
  have hh : PowerSeries.map ι h = PowerSeries.rescale (u : K) (disk s S.d.divX) := by
    ext j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, disk_coeff, Polynomial.coeff_divX,
      PowerSeries.coeff_mk, mul_comm ((u : K)^j)]
    rfl
  have uh : IsUnit h := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    have aux (x : V) (e : x = 1) : IsUnit x := e.symm ▸ isUnit_one
    refine aux _ (Subtype.ext ?_)
    change s (S.d.coeff _) * (u : K)^0 = 1
    rw [S.coeff_one, map_one, pow_zero, mul_one]
  have e : insertDisk u h = narrow u s S.d.divX := by
    apply Subtype.ext
    apply rescale_injective u
    change rescale u (infl u h) =
      rescale u (((pouch u).val.toRingHom.comp (narrow u s)) _)
    rw [infl_eq, hh, narrow_point, ← rescale_coe]; rfl
  rw [show S.d = Polynomial.X * S.d.divX by
    simpa [S.coeff_zero] using S.d.X_mul_divX_add.symm, map_mul, ← e]
  refine IsUnit.mul ?_ (uh.map _)
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,single_mem u (-1) 1⟩, ?_⟩
  rw [narrow, Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  apply Subtype.ext
  change HahnSeries.single 1 1 * HahnSeries.single (-1) 1 = (1 : K⸨X⸩)
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl

variable (O : Subring k)

lemma narrow_lift
    (hO : ∀ x ∈ O, ‖s x‖ ≤ 1)
    (c : k) (hc : s c = u) :
    ∃ j : (O)[X] →+* (V)⟦X⟧,
      PowerSeries.constantCoeff (j .X) = 0 ∧
      (infl u).comp j = (disk s).comp (scale O.subtype c⁻¹) ∧
      (insertDisk u).comp j = (narrow u s).comp (scale O.subtype c⁻¹) := by
  let t := (s.comp O.subtype).codRestrict V (fun x => hO _ x.prop)
  let j := Polynomial.eval₂RingHom (PowerSeries.C.comp t) .X
  have e : (infl u).comp j = (disk s).comp (scale O.subtype c⁻¹) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [j,infl,disk]
      ext n
      rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C,PowerSeries.coeff_C]
      split
      · subst n; rw [pow_zero, one_mul]; rfl
      · rw [mul_zero]
    · simp [j,infl,disk,hc]
  refine ⟨j, by simp [j], e, RingHom.ext fun x => Subtype.ext ?_⟩
  change powerIn K (((infl u).comp j) x) =
    ((pouch u).val.toRingHom.comp (narrow u s)) (scale O.subtype c⁻¹ x)
  rw [e,narrow_point]
  rfl

open MumfordTate.M

attribute [local instance] localConstant StrictHenselian.power

variable {n r : ℕ} {S : Scene n r k}
variable [EtCellPBC.{0}] [CenterExcision]

lemma mail_mem [IsAlgClosed K] (m : ℕ) [NeZero m]
    {M : Type} [CommRing M] [Algebra S.line.R M] (I : Inlay S M m)
    (hO : ∀ x ∈ O, ‖s x‖ ≤ 1)
    (c : k) (hc : s c = u)
    (hm : HasModel S.beacon (scale O.subtype c⁻¹))
    (hd : ∀ j, ‖s (S.d.coeff (j+1)) * (u : K)^j‖ ≤ 1)
    (y) : I.mail s y ∈ pouch u := by
  have := strictHenselian_val V
  obtain ⟨j,hj,e,e'⟩ := narrow_lift u s O hO c hc
  obtain ⟨F,t,b,hf,hp,hb⟩ := hm
  obtain ⟨a,ha⟩ := (move_bijective hp PowerSeries.constantCoeff (f := j) rfl r m).2
    (center b hj m)
  have aa : send t (infl u) e a = core S s m := by
    have z : (ι).comp (PowerSeries.constantCoeff.comp j) =
        (zeroPt s).comp (scale O.subtype c⁻¹) := by
      rw [← RingHom.comp_assoc, ← cc_infl u, RingHom.comp_assoc, e,
        ← RingHom.comp_assoc, disk_zero]
    apply core_unique
    erw [move_send, ← hb, ← send_center _ _ _ _ z hj, ← ha, send_move]
    exact send_congr _ (cc_infl u) _
  have a' : move _ (narrow_point u s) (send t _ e' a) = halo S s m := by
    erw [halo, ← aa, move_send, move_send]
    rfl
  rw [mail, ← a', I.natural (narrow_unit u s S hd)]
  exact Subtype.property _

/-- The cusp expansion has bounded coefficients at any nonarchimedean
place admitting a model. -/
public theorem guard [CharZero k] {m : ℕ} [NeZero m]
    {M : Type} [CommRing M] [Algebra S.line.R M] (I : Inlay S M m)
    (y) : Guarded S (I.postcard y) := by
  intro v hv O hO c hc hm hd
  obtain ⟨L,_,_,_,_,t,ht⟩ := Gauss.exists_algClosed v hv
  let w := Units.mk0 (t c) ((map_ne_zero t).mpr hc)
  have h := mail_mem w t O m I (by simp [ht]; exact hO) c rfl hm (fun j => by
    change ‖_ * t c ^ _‖ ≤ _
    rw [← map_pow, ← map_mul, ht]; exact hd j) y
  rw [← I.postcard_agree] at h
  change LaurentBounded _ (rescale w _) at h
  obtain ⟨B,hB⟩ := h
  refine ⟨B, fun i => ?_⟩
  specialize hB i
  rw [coeff_rescale, coeff_mapHom, Units.val_zpow_eq_zpow_val, mul_comm] at hB
  rw [← ht, map_mul, map_zpow₀]
  exact hB

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Inlay
