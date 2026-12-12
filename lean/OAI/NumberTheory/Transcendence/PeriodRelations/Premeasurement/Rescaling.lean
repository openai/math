module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Conditions
import all OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Conditions
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.IntegralModels
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeAlong
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Changing rings and rescaling

Scene `Cart` from S to S' over a map of coefficient rings and a scaling
unit c: substitute c·X for X. Base change, scaling and ordinary line
identifications. Induced comparison of Betti groups; transport;
monodromy.

Polynomial arguments based on `One/M/Fam/Rescale`.

For beacon marking and validity transfer see Change (planned).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Polynomial MumfordTate.M Betti Curves FiniteMeasurement
open Matrix Module

variable {n r : ℕ}
variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']
variable {S : Scene n r A} {S' : Scene n r A'}
variable {s : A →+* ℂ} {s' : A' →+* ℂ}

/-! ## Geometry -/

def stretch (f : A →+* A') (c : A'ˣ) (d : A[X]) : A'[X] :=
  C (c⁻¹).val * scale f c d

section stretch

variable (f : A →+* A') (c : A'ˣ) (d : A[X])

lemma stretch_one : stretch f 1 d = d.map f := by
  simp [stretch, scale_one]

lemma scale_eq_comp : scale f c d = (d.map f).comp (C c.val * X) :=
  DFunLike.congr_fun (show scale f c =
    (scale (.id _) c.val).comp (mapRingHom f) by ext <;> simp) d

lemma coeff_stretch (i : ℕ) :
    (stretch f c d).coeff i = (c⁻¹).val * (f (d.coeff i) * c.val ^ i) := by
  rw [stretch, coeff_C_mul, scale_eq_comp, comp_C_mul_X_coeff, coeff_map]

lemma stretch_separable (h : d.Separable) : (stretch f c d).Separable := by
  obtain ⟨a, ha⟩ := (c.isUnit.map C).exists_left_inv
  rw [stretch, mul_comm]
  apply Separable.mul_unit _ ((c⁻¹).isUnit.map C)
  rw [scale_eq_comp, Separable, derivative_comp, derivative_C_mul, derivative_X, mul_one]
  exact IsCoprime.mul_right ⟨0, a, by simp [ha]⟩ (IsCoprime.map (h.map : (d.map f).Separable) (scale (.id _) c.val))

lemma top_stretch (h : IsUnit d.leadingCoeff) :
    IsUnit ((stretch f c d).coeff d.natDegree) := by
  rw [coeff_stretch]
  exact (c⁻¹).isUnit.mul ((h.map f).mul (c.isUnit.pow _))

lemma natDegree_stretch [Nontrivial A'] (h : IsUnit d.leadingCoeff) :
    (stretch f c d).natDegree = d.natDegree := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    (le_natDegree_of_ne_zero (top_stretch f c d h).ne_zero)
  intro i hi
  simp [coeff_stretch, coeff_eq_zero_of_natDegree_lt hi]

lemma leading_stretch (h : IsUnit d.leadingCoeff) :
    IsUnit (stretch f c d).leadingCoeff := by
  nontriviality A' using (Subsingleton.elim (1 : A') _ ▸ isUnit_one)
  rw [leadingCoeff, natDegree_stretch f c d h]
  exact top_stretch f c d h

lemma stretch_stretch (g : A' →+* A'') (b : A''ˣ) :
    stretch g b (stretch f c d) =
      stretch (g.comp f) (Units.map g c * b) d := by
  ext i
  rw [coeff_stretch, coeff_stretch, coeff_stretch, map_mul, map_mul, map_pow,
      _root_.mul_inv_rev, ← map_inv, Units.val_mul, Units.val_mul, mul_pow]
  simp only [Units.coe_map, RingHom.comp_apply]
  ac_rfl

end stretch

namespace Scene

/-- Cartesian base change over substitution, with d and beacon respected. -/
@[ext] structure Cart (S : Scene n r A) (S' : Scene n r A') (f : A →+* A') (c : A'ˣ) where
  d_eq : S'.d = stretch f c S.d
  cart : SFT.CartNat (Sp.map (scale f c)) S'.F S.F
  beacon_eq : S'.beacon = S.beacon.baseChange cart (dvd_scale _ _)

section

variable (S : Scene n r A) (f : A →+* A') (c : A'ˣ)

/-- Canonical base change with scaling. -/
def change : Scene n r A' where
  F := SFT.baseChangeDiag S.F (Sp.map (scale f c))
  beacon := S.beacon.baseChange (SFT.cartNat ..) (dvd_scale _ _)
  d := stretch f c S.d
  coeff_zero := by simp [coeff_stretch, S.coeff_zero]
  coeff_one := by simp [coeff_stretch, S.coeff_one]
  sep := stretch_separable _ _ _ S.sep
  leading := leading_stretch _ _ _ S.leading
  projective i := IsProjective.of_isPullback ((SFT.cartNat ..).app i).pb (S.projective i)
  smoothAt i x hx := by
    refine Scheme.Hom.SmoothAt.baseChange ((SFT.cartNat ..).app i).pb (S.smoothAt i _ ?_)
    rw [← Scheme.Hom.comp_apply, SFT.Cart.over, Scheme.Hom.comp_apply]
    intro h
    apply hx
    rw [stretch]
    apply Ideal.mul_mem_left
    exact h

abbrev changeCart : Cart S (S.change f c) f c :=
  ⟨rfl, SFT.cartNat .., rfl⟩

abbrev baseChange : Scene n r A' := S.change f 1

abbrev rescale (b : Aˣ) : Scene n r A := S.change (.id _) b

lemma d_baseChange : (S.baseChange f).d = S.d.map f := stretch_one ..

end

namespace Cart
variable {f : A →+* A'} {c : A'ˣ} (u : Cart S S' f c)

include u in
lemma natDegree [Nontrivial A'] : S'.d.natDegree = S.d.natDegree := by
  rw [u.d_eq, natDegree_stretch _ _ _ S.leading]

include u in
lemma toric (h : Toric S.beacon) : Toric S'.beacon := by
  rw [u.beacon_eq]
  exact h.baseChange ..

lemma face (i) : S'.beacon.face i =
    ((u.cart.app Cube.empty).hom : _ → _) ⁻¹' S.beacon.face i := by
  rw [u.beacon_eq]; rfl

section

variable {S'' : Scene n r A''} {g : A' →+* A''} {b : A''ˣ}

/-- Composition. -/
def trans (v : Cart S' S'' g b) :
    Cart S S'' (g.comp f) (Units.map g c * b) where
  d_eq := by rw [v.d_eq, u.d_eq, stretch_stretch]
  cart := (v.cart.comp u.cart).cast (by rw [← Sp.map_comp, scale_comp]; rfl)
  beacon_eq := by
    apply Beacon.ext
    funext i
    rw [v.face, u.face]
    rfl

end

abbrev along :
    Cell.Along S'.cell S.cell (Sp.map (scale f c)) :=
  Cube.along u.cart

lemma isCart_along : u.along.IsCart := Cube.isCart_along _

end Cart
end Scene

/-! ## Betti comparison -/

lemma point_scale {f : A →+* A'} (hs : s'.comp f = s) (c : A') {z z' : ℂ} (hz : s' c * z' = z) :
    (Sp.map (scale f c)).pt (point s' z') = point s z := by
  subst s z
  rw [point, Sp.map_pt, Sp.toRingHom_pt, point]
  congr 1
  ext <;> simp

namespace Scene.Cart

variable {f : A →+* A'} {c : A'ˣ}
variable (u : Cart S S' f c) (hs : s'.comp f = s)

include u hs in
lemma plane_iff (z : ℂ) :
    s' c * z ∈ S.plane s ↔ z ∈ S'.plane s' := by
  rw [mem_plane, mem_plane, u.d_eq, stretch, eval₂_mul, eval₂_C,
    mul_ne_zero_iff, and_iff_right (((c⁻¹).isUnit.map s').ne_zero)]
  subst s
  rw [scale_eq_comp, eval₂_comp]
  simp [eval₂_map]

include u hs in
lemma plane_inv_iff (z : ℂ) :
    (s' c)⁻¹ * z ∈ S'.plane s' ↔ z ∈ S.plane s := by
  rw [← u.plane_iff hs, mul_inv_cancel_left₀ (c.isUnit.map s').ne_zero]

/-- Identification of measuring planes. -/
def equiv (u : Cart S S' f c) (hs : s'.comp f = s) : S'.plane s' ≃ₜ S.plane s where
  toFun z := ⟨_, (u.plane_iff hs z).mpr z.prop⟩
  invFun z := ⟨_, (u.plane_inv_iff hs z).mpr z.prop⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left₀ (c.isUnit.map s').ne_zero _)
  right_inv _ := Subtype.ext (mul_inv_cancel_left₀ (c.isUnit.map s').ne_zero _)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

lemma coe_equiv (z : S'.plane s') :
    (u.equiv hs z : ℂ) = s' c * z := rfl

lemma coe_equiv_symm (z : S.plane s) :
    ((u.equiv hs).symm z : ℂ) = (s' c)⁻¹ * z := rfl

/-- Cohomology base change in any fiber. -/
def pull {z z' : ℂ} (hz : s' c * z' = z) (R : Type) [CommRing R] :
    S.B s z R ≃ₗ[R] S'.B s' z' R :=
  u.isCart_along.pullBEquiv R r (point_scale hs _ hz)

lemma pull_apply {z z' : ℂ} (hz : s' c * z' = z) (R : Type) [CommRing R] (x) :
    u.pull hs hz R x = u.along.pullB R r (point_scale hs _ hz) x := rfl

lemma coeff_pull {z z' : ℂ} (hz : s' c * z' = z)
    (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (v) :
    S'.coeff s' z' R T (u.pull hs hz R v) = u.pull hs hz T (S.coeff s z R T v) := by
  rw [coeff, Cell.castB_apply, coeff, Cell.castB_apply, pull_apply, pull_apply]
  exact Cell.Along.postS_pullB ..

variable {z w : S.plane s} {z' w' : S'.plane s'}
variable (hz : s' c * z' = (z : ℂ)) (hw : s' c * w' = (w : ℂ))

lemma pull_tr [StiffGeometry] (R : Type) [CommRing R]
    (p : Path z w) (q : Path z' w')
    (h : ∀ t, s' c * (q t : ℂ) = (p t : ℂ)) (v) :
    u.pull hs hw R (S.tr s R (.mk p) v) =
      S'.tr s' R (.mk q) (u.pull hs hz R v) := by
  rw [pull_apply, pull_apply]
  exact u.along.pullB_trPath R r (S'.stiff s') (S.stiff s) q p
    (fun t => point_scale hs _ (h t)) _ _ v

include u hs hz hw in
lemma exists_path (q : Path z' w') :
    ∃ p : Path z w, ∀ t, s' c * (q t : ℂ) = (p t : ℂ) := by
  obtain rfl : z = u.equiv hs z' := Subtype.ext hz.symm
  obtain rfl : w = u.equiv hs w' := Subtype.ext hw.symm
  exact ⟨q.map (u.equiv hs).continuous, fun _ => rfl⟩

include u hs hz hw in
lemma exists_path' (p : Path z w) :
    ∃ q : Path z' w', ∀ t, s' c * (q t : ℂ) = (p t : ℂ) := by
  obtain rfl : z' = (u.equiv hs).symm z := (u.equiv hs).eq_symm_apply.mpr (Subtype.ext hz)
  obtain rfl : w' = (u.equiv hs).symm w := (u.equiv hs).eq_symm_apply.mpr (Subtype.ext hw)
  exact ⟨p.map (u.equiv hs).symm.continuous, fun t =>
    congrArg Subtype.val ((u.equiv hs).apply_symm_apply _)⟩

variable {P : Shape}

/-- Seat pullback. -/
def seat (D : Seat S P s z) : Seat S' P s' z' where
  basis := D.basis.map (u.pull hs hz ℚ)
  integral := by
    refine Seat.transportBasis D.integral _ ((u.pull hs hz ℚ).toLinearMap.restrictScalars ℤ)
      (u.coeff_pull hs hz ℤ ℚ) ?_ (D.basis.map_apply _)
    rw [(u.pull hs hz ℤ).surjective.range_eq, Submodule.span_univ]

lemma seat_basis (D : Seat S P s z) (i) :
    (u.seat hs hz D).basis i = u.pull hs hz ℚ (D.basis i) :=
  D.basis.map_apply ..

lemma seat_coords (D : Seat S P s z) (v) :
    (u.seat hs hz D).coords (u.pull hs hz ℤ v) = D.coords v :=
  Seat.mapCoords D.integral _ _ ((u.pull hs hz ℚ).toLinearMap.restrictScalars ℤ)
    (u.coeff_pull hs hz ℤ ℚ) (u.seat_basis hs hz D) v

lemma seat_surjective :
    Function.Surjective (u.seat (P := P) hs hz) := by
  intro D'
  let b := D'.basis.map (u.pull hs hz ℚ).symm
  have hb : IntegralBasis (S.coeff s z ℤ ℚ) b := by
    refine Seat.transportBasis D'.integral (u.pull hs hz ℤ).symm
      ((u.pull hs hz ℚ).symm.toLinearMap.restrictScalars ℤ) ?_ ?_ (D'.basis.map_apply _)
    · intro v
      change _ = (u.pull hs hz ℚ).symm _
      apply (u.pull hs hz ℚ).injective
      rw [LinearEquiv.apply_symm_apply]
      simpa only [LinearEquiv.apply_symm_apply] using!
        (u.coeff_pull hs hz ℤ ℚ ((u.pull hs hz ℤ).symm v)).symm
    · rw [(u.pull hs hz ℤ).symm.surjective.range_eq, Submodule.span_univ]
  refine ⟨⟨b, hb⟩, Seat.ext <| DFunLike.ext _ _ fun i => ?_⟩
  rw [seat_basis]
  change u.pull hs hz ℚ (b i) = _
  unfold b
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply]

lemma seat_tr [StiffGeometry] (D : Seat S P s z)
    (p : Path z w) (q : Path z' w')
    (h : ∀ t, s' c * (q t : ℂ) = (p t : ℂ)) :
    u.seat hs hw (D.tr (.mk p)) = (u.seat hs hz D).tr (.mk q) := by
  ext i
  rw [seat_basis, Seat.tr_basis_apply, Seat.tr_basis_apply, seat_basis]
  exact u.pull_tr hs hz hw ℚ p q h _

lemma seat_monQ [StiffGeometry] (D : Seat S P s z)
    (p : Path z z) (q : Path z' z')
    (h : ∀ t, s' c * (q t : ℂ) = (p t : ℂ)) :
    (u.seat hs hz D).monQ (.mk q) = D.monQ (.mk p) := by
  apply Units.ext
  rw [← Seat.tr_toMatrix, ← Seat.tr_toMatrix, ← u.seat_tr hs hz hz D p q h]
  ext i j
  rw [Basis.toMatrix_apply, Basis.toMatrix_apply, seat_basis]
  simp [seat]

lemma seat_mon [StiffGeometry] (D : Seat S P s z)
    (p : Path z z) (q : Path z' z')
    (h : ∀ t, s' c * (q t : ℂ) = (p t : ℂ)) :
    (u.seat hs hz D).mon (.mk q) = D.mon (.mk p) := by
  rw [D.eq_mon_iff, Seat.map_mon, u.seat_monQ hs hz D p q h]

lemma seat_range_monQ [StiffGeometry] (D : Seat S P s z) :
    Set.range (u.seat hs hz D).monQ = Set.range D.monQ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    induction q with
    | mk q =>
      obtain ⟨p,h⟩ := u.exists_path hs hz hz q
      exact ⟨_, (u.seat_monQ hs hz D p q h).symm⟩
  · rintro _ ⟨p,rfl⟩
    induction p with
    | mk p =>
      obtain ⟨q,h⟩ := u.exists_path' hs hz hz p
      exact ⟨_, u.seat_monQ hs hz D p q h⟩

end Scene.Cart

/-! ## Special fiber compatibility -/

namespace Scene.Cart
variable {f : A →+* A'} {c : A'ˣ}
variable (u : Cart S S' f c)
variable {a : A} {a' : A'} (ha : c.val * a' = f a)

include ha in
lemma square_place :
    Sp.map f ≫ Sp.map (evalRingHom a) =
      Sp.map (evalRingHom a') ≫ Sp.map (scale f c) := by
  rw [← Sp.map_comp, ← Sp.map_comp]
  congr 1
  ext <;> simp [ha]

/-- Fiber base change. -/
def atFiber :
    Cell.Along (S'.fiber a') (S.fiber a) (Sp.map f) :=
  (S.cell.isCart_bc _).lift ((S'.cell.bc _).comp u.along) _ (square_place ha)

lemma isCart_atFiber : (u.atFiber ha).IsCart :=
  Cell.Along.IsCart.isCart_lift _ ((S'.cell.isCart_bc _).comp u.isCart_along) _ _

lemma comp'_atFiber :
    (u.atFiber ha).comp' (S.cell.bc _) _ (square_place ha) =
      (S'.cell.bc _).comp u.along :=
  Cell.Along.IsCart.lift_comp' ..

variable (hs : s'.comp f = s)

include hs in
lemma pt_comp :
    (Sp.map f).pt (Sp.pt s') = Sp.pt s := by rw [Sp.map_pt, Sp.toRingHom_pt, hs]

lemma pull_atFiber {z z' : ℂ} (e : s a = z) (e' : s' a' = z') (hz : s' c * z' = z)
    (R : Type) [CommRing R] (v) :
    (u.atFiber ha).pullB R r (pt_comp hs) (S.atFiber s a e R v) =
      S'.atFiber s' a' e' R (u.pull hs hz R v) := by
  subst z z'
  rw [atFiber_apply, ← Cell.Along.pullB_comp' _ _ _ _ _ (square_place ha),
    u.comp'_atFiber, Cell.Along.pullB_comp _ _ (point_eval s' a') (point_scale hs _ hz)]
  rfl

lemma pull_atBasis {z : S.plane s} {z' : S'.plane s'}
    (e : s a = (z : ℂ)) (e' : s' a' = (z' : ℂ)) (hz : s' c * z' = (z : ℂ))
    {P : Shape} (D : Seat S P s z) (i) :
    (u.atFiber ha).pullB ℚ r (pt_comp hs) (D.atBasis a e i) =
      (u.seat hs hz D).atBasis a' e' i := by
  rw [Seat.atBasis_apply, Seat.atBasis_apply, seat_basis]
  exact u.pull_atFiber ha hs e e' hz _ _

end Scene.Cart

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
