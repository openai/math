module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
public import OAI.NumberTheory.Transcendence.Deep.RZ.Place
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.NumberTheory.Transcendence.Deep.RZ.Plane
import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.AuxiliaryEstimates

/-!
# Residue fields of ultrafilter growth rings

For a logarithmic scale tending to infinity, the moderately growing germs
form a valuation ring whose residue field quotients by rapidly decaying germs.
The subexponentially growing germs form the valuation ring for the second
residue field. The corresponding places send a matrix entrywise to its
residue and commute with the matrix operations used below.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags RZ

public section

/-! ## Some place API -/

section

variable {F G ι : Type*} [Field F] [Field G] (p : Place F G)
variable {x : F}

lemma maps_zero_iff_inv_notMem (hx : x ≠ 0) :
    p.Maps x 0 ↔ x⁻¹ ∉ p.dom := by
  constructor
  · rintro h ⟨y, hy⟩
    apply hy.not_inv_zero (inv_ne_zero hx)
    rwa [inv_inv]
  · intro h
    simpa only [Place.Maps, inv_inv] using (p.complete x⁻¹).resolve_left h

lemma nonzero_of_inv_mem {y : G} (h : p.Maps x y) (hx : x ≠ 0)
    (hd : x⁻¹ ∈ p.dom) : y ≠ 0 :=
  fun e => (maps_zero_iff_inv_notMem p hx).mp (e ▸ h) hd

lemma maps_natCast (n : ℕ) : p.Maps n n := natCast_mem p.graph n

lemma maps_intCast (n : ℤ) : p.Maps n n := intCast_mem p.graph n

lemma maps_ratCast [CharZero G] (q : ℚ) : p.Maps q q := by
  rw [Rat.cast_def, Rat.cast_def, div_eq_mul_inv, div_eq_mul_inv]
  exact (maps_intCast p q.num).mul ((maps_natCast p q.den).inv (Nat.cast_ne_zero.mpr q.den_nz))

lemma maps_prod {s : Finset ι} {x : ι → F} {y : ι → G}
    (h : ∀ i ∈ s, p.Maps (x i) (y i)) :
    p.Maps (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  rw [Place.Maps, prod_mk_prod]
  exact p.graph.prod_mem h

lemma maps_of_difference {w : F} {y : G}
    (h : p.Maps x y) (k : p.Maps (w - x) 0) : p.Maps w y := by
  simpa only [sub_add_cancel, zero_add] using k.add h

open IsLocalRing

private lemma res_surj (V : ValuationSubring F) (y : ResidueField V) :
    ∃ x, (Place.res V).Maps x y := by
  obtain ⟨x, rfl⟩ := residue_surjective y
  exact ⟨x, (Place.ofValuation_maps _).mpr ⟨x.property, rfl⟩⟩

end

/-! ## Growth places

Places from the growth valuation rings of complex ultrafilter germs.
-/

section

variable {ι : Type*} {u : Ultrafilter ι} (r : LogScale u) {x : UltraGerm u ℂ}

private def mildRing : ValuationSubring (UltraGerm u ℂ) where
  toSubring := r.mildRing
  mem_or_inv_mem' x := by
    change r.Mild x ∨ r.Mild x⁻¹
    by_cases hx : x = 0
    · exact .inl (hx ▸ r.good_zero)
    exact or_iff_not_imp_right.mpr fun h => ((r.tiny_iff_not_mild_inv hx).mpr h).isMild

private def subRing : ValuationSubring (UltraGerm u ℂ) where
  toSubring := r.subRing
  mem_or_inv_mem' x := by
    change r.Sub x ∨ r.Sub x⁻¹
    by_cases hx : x = 0
    · exact .inl (hx ▸ r.good_zero)
    exact or_iff_not_imp_right.mpr fun h => ((r.low_iff_not_sub_inv hx).mpr h).toSub

/-- Residue field of the valuation ring of moderately growing germs. -/
def ModerateResidueField : Type _ := IsLocalRing.ResidueField (mildRing r)

@[no_expose]
instance : Field (ModerateResidueField r) := by unfold ModerateResidueField; infer_instance

def moderatePlace : Place (UltraGerm u ℂ) (ModerateResidueField r) :=
  Place.res (mildRing r)

lemma mem_moderatePlace : x ∈ (moderatePlace r).dom ↔ r.Mild x := by
  change x ∈ (Place.res (mildRing r)).dom ↔ _
  rw [Place.res_dom]
  rfl

lemma moderatePlace_maps_zero : (moderatePlace r).Maps x 0 ↔ r.Tiny x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact iff_of_true (moderatePlace r).zero r.good_zero
  rw [maps_zero_iff_inv_notMem _ hx, mem_moderatePlace, r.tiny_iff_not_mild_inv hx]

lemma moderatePlace_surjective (y : ModerateResidueField r) : ∃ x, (moderatePlace r).Maps x y :=
  res_surj (mildRing r) y

lemma moderatePlace_maps_eval (h : r.Mild x) : (moderatePlace r).Maps x ((moderatePlace r).eval x) :=
  (moderatePlace r).maps_eval ((mem_moderatePlace r).mpr h)

lemma moderatePlace_residue_eq_iff {y : UltraGerm u ℂ} {a b : ModerateResidueField r}
    (hx : (moderatePlace r).Maps x a) (hy : (moderatePlace r).Maps y b) :
    a = b ↔ r.Tiny (x - y) := by
  rw [← sub_eq_zero, ← moderatePlace_maps_zero]
  exact ⟨fun h => h ▸ hx.sub hy, (hx.sub hy).unique⟩

def moderateConstant : ℂ →+* ModerateResidueField r :=
  (moderatePlace r).toHom.comp ((constGerm u).codRestrict (moderatePlace r).dom fun z =>
    (mem_moderatePlace r).mpr (r.sub_const z).toMild)

lemma maps_moderateConstant (z : ℂ) : (moderatePlace r).Maps (constGerm u z) (moderateConstant r z) :=
  moderatePlace_maps_eval r (r.sub_const z).toMild

instance : CharZero (ModerateResidueField r) :=
  (RingHom.charZero_iff (moderateConstant r).injective).mp inferInstance

/-- Residue field of the valuation ring of subexponential germs. -/
def SubexponentialResidueField : Type _ := IsLocalRing.ResidueField (subRing r)

@[no_expose]
instance : Field (SubexponentialResidueField r) := by unfold SubexponentialResidueField; infer_instance

def subexponentialPlace : Place (UltraGerm u ℂ) (SubexponentialResidueField r) :=
  Place.res (subRing r)

lemma mem_subexponentialPlace : x ∈ (subexponentialPlace r).dom ↔ r.Sub x := by
  change x ∈ (Place.res (subRing r)).dom ↔ _
  rw [Place.res_dom]
  rfl

lemma subexponentialPlace_maps_zero : (subexponentialPlace r).Maps x 0 ↔ r.Low x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact iff_of_true (subexponentialPlace r).zero r.good_zero
  rw [maps_zero_iff_inv_notMem _ hx, mem_subexponentialPlace, r.low_iff_not_sub_inv hx]

lemma subexponentialPlace_surjective (y : SubexponentialResidueField r) : ∃ x, (subexponentialPlace r).Maps x y :=
  res_surj (subRing r) y

lemma subexponentialPlace_maps_eval (h : r.Sub x) : (subexponentialPlace r).Maps x ((subexponentialPlace r).eval x) :=
  (subexponentialPlace r).maps_eval ((mem_subexponentialPlace r).mpr h)

lemma subexponentialPlace_residue_eq_iff {y : UltraGerm u ℂ} {a b : SubexponentialResidueField r}
    (hx : (subexponentialPlace r).Maps x a) (hy : (subexponentialPlace r).Maps y b) :
    a = b ↔ r.Low (x - y) := by
  rw [← sub_eq_zero, ← subexponentialPlace_maps_zero]
  exact ⟨fun h => h ▸ hx.sub hy, (hx.sub hy).unique⟩

def subexponentialConstant : ℂ →+* SubexponentialResidueField r :=
  (subexponentialPlace r).toHom.comp ((constGerm u).codRestrict (subexponentialPlace r).dom fun z =>
    (mem_subexponentialPlace r).mpr (r.sub_const z))

lemma maps_subexponentialConstant (z : ℂ) : (subexponentialPlace r).Maps (constGerm u z) (subexponentialConstant r z) :=
  subexponentialPlace_maps_eval r (r.sub_const z)

instance : CharZero (SubexponentialResidueField r) :=
  (RingHom.charZero_iff (subexponentialConstant r).injective).mp inferInstance

end

end

@[expose] public section

/-! ## Matrix transfer -/

variable {F G ι I J K : Type*} [Field F] [Field G]

/-- Entrywise through a place. -/
def MapsMat (p : Place F G) (X : Matrix I J F) (A : Matrix I J G) : Prop :=
  ∀ i j, p.Maps (X i j) (A i j)

namespace MapsMat

variable {p : Place F G} {X Y : Matrix I J F} {A B : Matrix I J G}

lemma eval_eq (h : MapsMat p X A) : X.map p.eval = A :=
  Matrix.ext fun i j => (h i j).eval_eq

lemma eval (h : ∀ i j, X i j ∈ p.dom) : MapsMat p X (X.map p.eval) :=
  fun i j => p.maps_eval (h i j)

lemma unique (h : MapsMat p X A) (k : MapsMat p X B) : A = B :=
  h.eval_eq.symm.trans k.eval_eq

lemma zero : MapsMat p (0 : Matrix I J F) 0 := fun _ _ => p.zero

lemma one [DecidableEq I] : MapsMat p (1 : Matrix I I F) 1 := by
  intro i j
  rw [Matrix.one_apply, Matrix.one_apply]
  split
  · exact p.one
  · exact p.zero

lemma neg (h : MapsMat p X A) : MapsMat p (-X) (-A) :=
  fun i j => (h i j).neg

lemma add (h : MapsMat p X A) (k : MapsMat p Y B) : MapsMat p (X + Y) (A + B) :=
  fun i j => (h i j).add (k i j)

lemma sub (h : MapsMat p X A) (k : MapsMat p Y B) : MapsMat p (X - Y) (A - B) :=
  fun i j => (h i j).sub (k i j)

lemma mul [Fintype J] {Y : Matrix J K F} {B : Matrix J K G}
    (h : MapsMat p X A) (k : MapsMat p Y B) : MapsMat p (X * Y) (A * B) :=
  fun i j => Place.maps_sum (p := p) Finset.univ fun t _ => (h i t).mul (k t j)

lemma submatrix (h : MapsMat p X A) (f : ι → I) (g : K → J) :
    MapsMat p (X.submatrix f g) (A.submatrix f g) :=
  fun i j => h (f i) (g j)

lemma diagonal [DecidableEq I] {x : I → F} {a : I → G} (h : ∀ i, p.Maps (x i) (a i)) :
    MapsMat p (Matrix.diagonal x) (Matrix.diagonal a) := by
  intro i j
  by_cases e : i = j
  · rw [e, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact h j
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ e]
    exact p.zero

lemma transpose (h : MapsMat p X A) : MapsMat p X.transpose A.transpose :=
  fun j i => h i j

lemma smul {x : F} {a : G} (h : MapsMat p X A) (k : p.Maps x a) :
    MapsMat p (x • X) (a • A) :=
  fun i j => k.mul (h i j)

lemma map_dom (Y : Matrix I J p.dom) :
    MapsMat p (Y.map p.dom.subtype) (Y.map p.toHom) :=
  fun i j => p.maps_toHom (Y i j)

/-- Work over the valuation ring. -/
lemma lift (h : MapsMat p X A) :
    ∃ Y : Matrix I J p.dom, X = Y.map p.dom.subtype ∧ A = Y.map p.toHom := by
  let Y : Matrix I J p.dom := Matrix.of fun i j => ⟨X i j, (h i j).mem⟩
  exact ⟨Y, rfl, h.unique (map_dom Y)⟩

section Square

variable [Fintype I] [DecidableEq I] {M : Matrix I I F} {P : Matrix I I G}

lemma det (h : MapsMat p M P) : p.Maps M.det P.det := by
  obtain ⟨N, rfl, rfl⟩ := h.lift
  change p.Maps (p.dom.subtype.mapMatrix N).det (p.toHom.mapMatrix N).det
  rw [← RingHom.map_det, ← RingHom.map_det]
  exact p.maps_toHom _

lemma isUnit_det (h : MapsMat p M P) (hu : IsUnit P.det) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr (h.det.ne_zero hu.ne_zero)

lemma adjugate (h : MapsMat p M P) : MapsMat p M.adjugate P.adjugate := by
  obtain ⟨N, rfl, rfl⟩ := h.lift
  change MapsMat p (p.dom.subtype.mapMatrix N).adjugate (p.toHom.mapMatrix N).adjugate
  rw [← RingHom.map_adjugate, ← RingHom.map_adjugate]
  exact map_dom _

lemma inv (h : MapsMat p M P) (hu : IsUnit P.det) : MapsMat p M⁻¹ P⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact h.adjugate.smul (h.det.inv hu.ne_zero)

end Square

end MapsMat

namespace MapsMat

variable {u : Ultrafilter ι} {X : Matrix I J (UltraGerm u ℂ)}

lemma all_mild {r : LogScale u} {A : Matrix I J (ModerateResidueField r)} (h : MapsMat (moderatePlace r) X A) :
    r.All .mild X :=
  fun i j => (mem_moderatePlace r).mp (h i j).mem

lemma of_mild (r : LogScale u) (h : r.All .mild X) :
    MapsMat (moderatePlace r) X (X.map (moderatePlace r).eval) :=
  fun i j => moderatePlace_maps_eval r (h i j)

lemma tiny_iff (r : LogScale u) : r.All .tiny X ↔ MapsMat (moderatePlace r) X 0 :=
  ⟨fun h i j => (moderatePlace_maps_zero r).mpr (h i j), fun h i j => (moderatePlace_maps_zero r).mp (h i j)⟩

lemma all_sub {r : LogScale u} {A : Matrix I J (SubexponentialResidueField r)} (h : MapsMat (LocalJets.subexponentialPlace r) X A) :
    r.All .sub X :=
  fun i j => (mem_subexponentialPlace r).mp (h i j).mem

lemma of_sub (r : LogScale u) (h : r.All .sub X) :
    MapsMat (LocalJets.subexponentialPlace r) X (X.map (LocalJets.subexponentialPlace r).eval) :=
  fun i j => subexponentialPlace_maps_eval r (h i j)

lemma low_iff (r : LogScale u) : r.All .low X ↔ MapsMat (LocalJets.subexponentialPlace r) X 0 :=
  ⟨fun h i j => (subexponentialPlace_maps_zero r).mpr (h i j), fun h i j => (subexponentialPlace_maps_zero r).mp (h i j)⟩

end MapsMat

end
end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
