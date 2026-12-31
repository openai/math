module

public import OAI.NumberTheory.Langlands.Near.Trail
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Rotation and its shifted difference operators
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open Analysis.Langlands ArithmeticGeometry.Langlands

open FF NearDisc
open scoped MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type}

section
omit [Theory]

lemma chill_mul (m : ℕ) (x y : Snow p) :
    chill m (x*y) = chill m x * chill m y :=
  ext_melt fun n => by rw [map_mul,melt_chill,melt_chill,melt_chill,map_mul]

lemma chill_zero (m : ℕ) : chill m (0 : Snow p) = 0 :=
  ext_melt fun n => by rw [melt_chill,map_zero,map_zero]

lemma chill_start (x : Snow p) : chill 0 x = x :=
  ext_melt fun n => by rw [melt_chill,zero_add]

def Looping (z : Snow p) := melt 0 z = 1

variable (p)

/-- Our basic rotation. -/
def zest : Snow p := Tilt.eps p

lemma zest_loop : Looping (zest p) := Tilt.sharp_eps p

end

variable (p I)

omit [I.IsBounded] in section
/-- The q parameter. -/
def hue : Glass p I := ice I (zest p)

def shade (m : ℕ) : Glass p I := ice I (chill m (zest p))

lemma shade_pow (m : ℕ) : shade p I m ^ p ^ m = hue p I := by
  rw [shade, ← map_pow, chill_pow,hue]

end

lemma hue_pow_le (k : ℕ) : ‖hue p I ^ k‖ ≤ 1 :=
  tidy_pow (ice_le ..) _

/-- Scalar hypothesis for the slab solver. -/
structure Gaps (C : ℝ) : Prop where
  large : 1 ≤ C
  injective : Function.Injective (ice I (p:=p))
  integer (k : ℕ) : 0 < k → hue p I ^ k - 1 ≠ 0
  fractional (k m i : ℕ) : 0 < i → i < p^m →
    ∃ a : Glass p I, ‖a‖ ≤ C ∧ a * (hue p I^k * shade p I m^i - 1) = 1

variable {p I}

def turn (z : Snow p) : FieldRow p I H →ₐ[Glass p I] FieldRow p I H :=
  Row.pull (fun t => (z*t.1,t.2))

@[simp] lemma turn_apply (z : Snow p) (f : FieldRow p I H) (t) :
    turn z f t = f (z*t.1,t.2) := rfl

lemma turn_le (z : Snow p) (f : FieldRow p I H) :
    ‖turn z f‖ ≤ ‖f‖ := Row.pull_le _ _

lemma turn_ridge (z : Snow p) (m : ℕ) :
    turn z (ridge p I H m) = ice I (chill m z) • ridge p I H m :=
  Row.ext fun _ => by simp [chill_mul]

def ripple (k : ℕ) (f : FieldRow p I H) :=
  hue p I ^ k • turn (zest p) f - f

lemma ripple_sub (k) (f g : FieldRow p I H) :
    ripple k f - ripple k g = ripple k (f-g) := by
  rw [ripple,ripple,ripple,map_sub,smul_sub,sub_sub_sub_comm]

lemma ripple_le (k) (f : FieldRow p I H) :
    ‖ripple k f‖ ≤ ‖f‖ :=
  NA.sub_le ((norm_smul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hue_pow_le ..)).trans (turn_le _ f))) le_rfl

def spin (z : Snow p) : Panel p n I H →ₐ[Glass p I] Panel p n I H :=
  (turn z).mapMatrix

lemma see_spin (z : Snow p) (X : Panel p n I H) (t) :
    see t (spin z X) = see (z*t.1,t.2) X := rfl

lemma spin_le (z) (X : Panel p n I H) :
    ‖spin z X‖ ≤ ‖X‖ := MNA.norm_map_le _ (turn_le z)

lemma spin_comm (z w) (X : Panel p n I H) :
    spin z (spin w X) = spin w (spin z X) :=
  Matrix.ext fun i j => Row.ext fun t =>
    congrArg (fun a => X i j (a,t.2)) (mul_left_comm _ _ _)

def wave (k : ℕ) : Panel p n I H →+ Panel p n I H where
  toFun X := hue p I ^ k • spin (zest p) X - X
  map_zero' := by simp
  map_add' X Y := by rw [map_add,smul_add,add_sub_add_comm]

lemma wave_eq (k) (X : Panel p n I H) :
    wave k X = hue p I ^ k • spin (zest p) X - X := rfl

lemma wave_apply (k) (X : Panel p n I H) (i j) :
    wave k X i j = ripple k (X i j) := rfl

lemma wave_le (k) (X : Panel p n I H) :
    ‖wave k X‖ ≤ ‖X‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  rw [wave_apply]
  exact (ripple_le ..).trans (MNA.entry_le X i j)

def climb (m : ℕ) : Panel p n I H →ₗ[Glass p I] Panel p n I H where
  toFun X := ridge p I H 0 ^ m • X
  map_add' X Y := smul_add _ X Y
  map_smul' a X := smul_comm _ a X

lemma climb_eq (m) (X : Panel p n I H) :
    climb m X = ridge p I H 0 ^ m • X := rfl

lemma climb_zero (X : Panel p n I H) :
    climb 0 X = X := by rw [climb_eq,pow_zero,one_smul]

lemma climb_add (m k) (X : Panel p n I H) :
    climb (m+k) X = climb m (climb k X) := by
  simp only [climb_eq,pow_add,mul_smul]

lemma climb_mul (m) (X Y : Panel p n I H) :
    climb m X * Y = climb m (X*Y) := smul_mul_assoc _ _ _

lemma mul_climb (m) (X Y : Panel p n I H) :
    X * climb m Y = climb m (X*Y) := mul_smul_comm _ _ _

lemma see_climb (m) (X : Panel p n I H) (t) :
    see t (climb m X) = ice I t.1 ^ m • see t X := by
  rw [climb_eq,see_smul,Row.pow_apply,ridge_apply,chill_start]

lemma see_ext {X Y : Panel p n I H} (h : ∀ t, see t X = see t Y) : X = Y :=
  Matrix.ext fun i j => Row.ext fun t => congrArg (fun z => z i j) (h t)

lemma spin_climb (z : Snow p) (m) (X : Panel p n I H) :
    spin z (climb m X) = climb m (ice I z ^ m • spin z X) := by
  refine see_ext fun t => ?_
  rw [see_spin,see_climb,see_climb,map_smul,see_spin,map_mul,mul_pow,
    smul_comm, mul_smul]

lemma wave_climb (k m) (X : Panel p n I H) :
    wave k (climb m X) = climb m (wave (k+m) X) := by
  rw [wave_eq,wave_eq,spin_climb,pow_add,mul_smul,map_sub,← map_smul]
  rfl

variable [Group H]

lemma eye_spin (z : Snow p) (X : Panel p n I H) :
    eye (spin z X) = eye X := by
  simp [eye,see_spin]

lemma eye_wave (k) (X : Panel p n I H) :
    eye (wave k X) = (hue p I ^ k - 1) • eye X := by
  rw [wave_eq,map_sub,map_smul,eye_spin,sub_smul,one_smul]

lemma eye_climb {m} (hm : 0 < m) (X : Panel p n I H) : eye (climb m X) = 0 := by
  simp [eye,see_climb, zero_pow hm.ne']

lemma climb_le (m) (X : Panel p n I H) :
    ‖climb m X‖ ≤ ‖X‖ :=
  (norm_smul_le ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (tidy_pow (ridge_le ..) m))

namespace Trail

variable [TopologicalSpace H] {T : Trail p n H} {u v : Bool} {X : Panel p n I H}

lemma Band.climb (h : T.Band u v X) (m) : T.Band u v (Near.climb m X) :=
  h.scale (pow_mem (ridge_shelf p I H 0) m)

def Spins (T : Trail p n H) (I : Region) [I.IsBounded] : Prop :=
  ∀ (z : Snow p), Looping z → ∀ ⦃u v X⦄, T.Band u v X → T.Band (I:=I) u v (spin z X)

lemma Band.wave (h : T.Band u v X) (s : T.Spins I) (k) :
    T.Band u v (Near.wave k X) :=
  ((s _ (zest_loop p) h).smul _).sub h

end Trail
end OAI.NumberTheory.Langlands.Near
