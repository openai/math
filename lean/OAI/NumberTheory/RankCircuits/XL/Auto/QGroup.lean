module

public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2

/-!
# Positive rational GL₂
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


/-- Rational matrices of positive determinant. -/
@[ext] structure QG where
  m : GL2 ℚ
  pos : 0 < (m.det : ℚ)

namespace QG

instance : One QG := ⟨⟨1, by simp⟩⟩

instance : Mul QG :=
  ⟨fun x y => ⟨x.m * y.m, by simpa using mul_pos x.pos y.pos⟩⟩

instance : Inv QG :=
  ⟨fun x => ⟨x.m⁻¹, by simpa using x.pos⟩⟩

@[simp] lemma one_m : (1 : QG).m = 1 := rfl
@[simp] lemma mul_m (x y : QG) : (x * y).m = x.m * y.m := rfl
@[simp] lemma inv_m (x : QG) : (x⁻¹).m = x.m⁻¹ := rfl

instance : Group QG where
  one_mul _ := QG.ext (one_mul _)
  mul_one _ := QG.ext (mul_one _)
  mul_assoc _ _ _ := QG.ext (mul_assoc ..)
  inv_mul_cancel _ := QG.ext (inv_mul_cancel _)

def toGL2 : QG →* GL2 ℚ where
  toFun := m
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma toGL2_apply (x : QG) : toGL2 x = x.m := rfl

@[simp] lemma pow_m (x : QG) (n : ℕ) : (x ^ n).m = x.m ^ n := map_pow toGL2 _ _
@[simp] lemma zpow_m (x : QG) (n : ℤ) : (x ^ n).m = x.m ^ n := map_zpow toGL2 _ _


/-- From entries. -/
def of (a b c d : ℚ) (h : 0 < a * d - b * c) : QG :=
  ⟨⟨a,b,c,d,isUnit_iff_ne_zero.mpr h.ne'⟩, h⟩

@[simp] lemma of_a (a b c d : ℚ) (h) : (of a b c d h).m.a = a := rfl
@[simp] lemma of_b (a b c d : ℚ) (h) : (of a b c d h).m.b = b := rfl
@[simp] lemma of_c (a b c d : ℚ) (h) : (of a b c d h).m.c = c := rfl
@[simp] lemma of_d (a b c d : ℚ) (h) : (of a b c d h).m.d = d := rfl

def upper (x : ℚ) : QG := ⟨GL2.upper x, by simp⟩
@[simp] lemma upper_m (x : ℚ) : (upper x).m = GL2.upper x := rfl
lemma upper_add (x y : ℚ) : upper (x+y) = upper x * upper y :=
  QG.ext (GL2.upper_add ..)

def lower (x : ℚ) : QG := ⟨GL2.lower x, by simp⟩
@[simp] lemma lower_m (x : ℚ) : (lower x).m = GL2.lower x := rfl
lemma lower_add (x y : ℚ) : lower (x+y) = lower x * lower y :=
  QG.ext (GL2.lower_add ..)

def turn : QG := ⟨GL2.turn, by simp⟩
@[simp] lemma turn_m : turn.m = GL2.turn := rfl

def diagA (x : ℚ) (hx : 0 < x) : QG :=
  ⟨GL2.diagA (Units.mk0 x hx.ne'), by simpa⟩

@[simp] lemma diagA_m (x : ℚ) (hx) :
    (diagA x hx).m = GL2.diagA (Units.mk0 x hx.ne') := rfl

def diagD (x : ℚ) (hx : 0 < x) : QG :=
  ⟨GL2.diagD (Units.mk0 x hx.ne'), by simpa⟩

@[simp] lemma diagD_m (x : ℚ) (hx) :
    (diagD x hx).m = GL2.diagD (Units.mk0 x hx.ne') := rfl

def scalar : ℚˣ →* QG where
  toFun u := ⟨GL2.scalar u, by simpa using sq_pos_of_ne_zero u.ne_zero⟩
  map_one' := QG.ext (map_one _)
  map_mul' x y := QG.ext (map_mul GL2.scalar x y)

@[simp] lemma scalar_m (u : ℚˣ) : (scalar u).m = GL2.scalar u := rfl

end QG

section

variable (R : Type*) [CommRing R]

/-- Integral special linear group in any GL₂. -/
def sg : SG →* GL2 R :=
  (GL2.map (Int.castRingHom R)).comp GL2.ofSL

variable (γ : SG)

@[simp] lemma det_sg : (sg R γ).det = 1 := by simp [sg]

@[simp] lemma sg_a : (sg R γ).a = γ 0 0 := rfl
@[simp] lemma sg_b : (sg R γ).b = γ 0 1 := rfl
@[simp] lemma sg_c : (sg R γ).c = γ 1 0 := rfl
@[simp] lemma sg_d : (sg R γ).d = γ 1 1 := rfl

@[simp] lemma map_sg {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GL2.map f (sg R γ) = sg S γ := by ext <;> simp

lemma sg_injective [CharZero R] : Function.Injective (sg R) :=
  (GL2.map_injective (Int.castRingHom R) (Int.cast_injective)).comp GL2.ofSL_injective

end

/-- Rational inclusion of the integral special linear group. -/
def sgQ : SG →* QG where
  toFun γ := ⟨sg ℚ γ, by simp⟩
  map_one' := QG.ext (map_one (sg ℚ))
  map_mul' x y := QG.ext (map_mul (sg ℚ) x y)

@[simp] lemma sgQ_m (γ : SG) : (sgQ γ).m = sg ℚ γ := rfl

lemma sgQ_injective : Function.Injective sgQ :=
  fun _ _ h => sg_injective ℚ (congrArg QG.m h)

end OAI.NumberTheory.RankCircuits.XL.Auto
