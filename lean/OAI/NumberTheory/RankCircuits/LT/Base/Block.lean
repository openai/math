module
public import OAI.NumberTheory.RankCircuits.LT.Base.Ground

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

private def equivariant (K : Type) [Field K] (_ : NumberField K) (r : Row) :
    Subalgebra (Ground r) (Emb K → Air r) where
  carrier := {x | ∀ (g : GalAir r) (a : Emb K), x (airLoc r g • a) = g (x a)}
  add_mem' := by intro x y hx hy g a; simp [hx g, hy g]
  mul_mem' := by intro x y hx hy g a; simp [hx g, hy g]
  algebraMap_mem' := by
    intro c g a
    exact (g.commutes c).symm

/-- The block of a number field above one rational place. -/
def B (K : Type) [Field K] [NumberField K] (r : Row) : Type :=
  equivariant K inferInstance r

namespace B
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

def ap (x : B K r) : Emb K → Air r := x.1

instance : CoeFun (B K r) (fun _ => Emb K → Air r) := ⟨ap⟩

lemma equiv (x : B K r) (g : GalAir r) (a : Emb K) :
    x (airLoc r g • a) = g (x a) := x.2 g a

@[ext] lemma ext {x y : B K r} (h : ∀ a, x a = y a) : x = y :=
  Subtype.ext (funext h)

@[no_expose] instance : NormedCommRing (B K r) :=
  inferInstanceAs (NormedCommRing (equivariant K inferInstance r))

@[no_expose] instance : NormedAlgebra (Ground r) (B K r) :=
  inferInstanceAs (NormedAlgebra (Ground r) (equivariant K inferInstance r))
variable {p : Nat.Primes}

-- Concrete specializations of the same instance to support instance search after reduction.
instance : NormedAlgebra ℝ (B K none) :=
  instNormedAlgebraGround (r:=none)

instance : NormedAlgebra ℚ_[p] (B K (some p)) :=
  instNormedAlgebraGround (r:=some p)

def mk (x : Emb K → Air r)
    (h : ∀ (g : GalAir r) (a : Emb K), x (airLoc r g • a) = g (x a)) : B K r :=
  ⟨x, h⟩

@[simp] lemma mk_apply (x : Emb K → Air r) (h) (a) : mk x h a = x a := by rfl

variable (x y : B K r) (a : Emb K)

@[simp] lemma zero_apply : (0:B K r) a = 0 := by rfl
@[simp] lemma add_apply : (x+y) a = x a + y a := by rfl
@[simp] lemma sub_apply : (x-y) a = x a - y a := by rfl
@[simp] lemma neg_apply : (-x) a = -x a := by rfl
@[simp] lemma one_apply : (1:B K r) a = 1 := by rfl
@[simp] lemma mul_apply : (x*y) a = x a * y a := by rfl

@[expose] def eval (r : Row) (a : Emb K) : B K r →+* Air r where
  toFun x := x a
  map_zero' := zero_apply a
  map_one' := one_apply a
  map_add' x y := add_apply x y a
  map_mul' x y := mul_apply x y a

@[simp] lemma eval_apply : eval r a x = x a := by rfl

instance : Nontrivial (B K r) := (eval r (Classical.arbitrary _)).domain_nontrivial
instance : NormOneClass (B K r) := by
  constructor
  change ‖(1 : Emb K → Air r)‖ = 1
  exact norm_one
instance : CharZero (B K r) := (eval r (Classical.arbitrary _)).charZero

@[simp] lemma natCast_apply (n : ℕ) : (n : B K r) a = n := map_natCast (eval r a) n
@[simp] lemma intCast_apply (n : ℤ) : (n : B K r) a = n := map_intCast (eval r a) n
@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : B K r) a = ofNat(n) :=
  natCast_apply a n

@[simp] lemma pow_apply (n : ℕ) : (x^n) a = x a ^ n := map_pow (eval r a) x n

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → B K r) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := map_sum (eval r a) _ _
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → B K r) :
    (∏ i ∈ s, f i) a = ∏ i ∈ s, f i a := map_prod (eval r a) _ _

lemma norm_le_iff {x : B K r} {b : ℝ} : ‖x‖ ≤ b ↔ ∀ a, ‖x a‖ ≤ b :=
  pi_norm_le_iff_of_nonempty x.ap

lemma norm_apply_le : ‖x a‖ ≤ ‖x‖ := norm_le_iff.mp le_rfl a

@[simp] lemma algebraMap_apply (c : Ground r) :
    (algebraMap (Ground r) (B K r) c) a = algebraMap _ _ c := by rfl
@[simp] lemma smul_apply (c : Ground r) : (c • x) a = c • x a := by rfl

@[simp] lemma algebraMap_apply_none (c : ℝ) :
    (algebraMap ℝ (B K none) c) a = algebraMap _ _ c := by rfl
@[simp] lemma smul_apply_none (c : ℝ) (x : B K none) : (c • x) a = c • x a := by rfl
@[simp] lemma eval_apply_none (x : B K none) : eval none a x = x a := rfl

@[simp] lemma algebraMap_apply_some (c : ℚ_[p]) :
    (algebraMap ℚ_[p] (B K (some p)) c) a = algebraMap _ _ c := by rfl
@[simp] lemma smul_apply_some (c : ℚ_[p]) (x : B K (some p)) : (c • x) a = c • x a := by rfl
@[simp] lemma eval_apply_some (x : B K (some p)) : eval (some p) a x = x a := rfl

instance : IsUltrametricDist (B K (some p)) := by
  constructor
  intro x y z
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  apply norm_le_iff.mpr
  intro a
  rw [sub_apply]
  have h := IsUltrametricDist.dist_triangle_max (x a) (y a) (z a)
  simp only [dist_eq_norm] at h
  exact h.trans (max_le_max ((x-y).norm_apply_le a) ((y-z).norm_apply_le a))

instance : MeasurableSpace (B K r) := borel _
instance : BorelSpace (B K r) := ⟨rfl⟩

@[fun_prop] lemma continuous_ap : Continuous (fun x : B K r => x a) :=
  (continuous_apply a).comp continuous_subtype_val


def diag (r : Row) : K →+* B K r where
  toFun y := mk (fun a => liftAir r (a y)) (fun g _ => lift_airLoc _ g _)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] lemma diag_apply (r : Row) (x : K) (a : Emb K) :
    diag r x a = liftAir r (a x) := by rfl

def map (r : Row) (f : K →+* L) : B K r →+* B L r where
  toFun x := mk (fun b => x (b.comp f)) (fun g b => x.equiv g (b.comp f))
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

variable (f : K →+* L)

@[simp] lemma map_apply (x : B K r) (b : Emb L) :
    map r f x b = x (b.comp f) := by rfl
@[simp] lemma map_diag (r : Row) (x : K) : map r f (diag r x) = diag r (f x) := by ext; simp
@[simp] lemma map_norm (x : B K r) : ‖map r f x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [norm_le_iff]; intro b; simpa using x.norm_apply_le (b.comp f)
  · rw [norm_le_iff]; intro a
    obtain ⟨b,rfl⟩ := a.extend f
    exact (map r f x).norm_apply_le b

lemma map_isometry (r : Row) (f : K →+* L) : Isometry (map r f) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, map_norm, ← dist_eq_norm]

@[fun_prop] lemma continuous_map (r : Row) (f : K →+* L) : Continuous (map r f) :=
  (map_isometry r f).continuous

lemma unit_iff : IsUnit x ↔ ∀ a, x a ≠ 0 := by
  refine ⟨fun h a => (h.map (eval r a)).ne_zero, fun h => ?_⟩
  rw [isUnit_iff_exists_inv]; refine ⟨
    mk (fun a => (x a)⁻¹) (by intro g a; simp only [x.equiv, map_inv₀]), ?_⟩
  ext a
  simp [h]
