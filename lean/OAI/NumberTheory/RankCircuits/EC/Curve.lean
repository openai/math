module
public import OAI.NumberTheory.RankCircuits.EC.Atlas

/-!
# Coordinates for the elliptic group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

/-- Usual normalized short discriminant, nonzero at smooth primes of residue
characteristic ≠ 2. -/
def discriminant (a b : ℤ) : ℤ := -16*(4*a^3 + 27*b^2)

/-- Projective nonsingularity, including characteristic ≠ 2. -/
def Smooth (a b : ℤ) (F : Type*) [Field F] : Prop :=
  (discriminant a b : F) ≠ 0

variable {F K : Type*} [Field F] [Field K] {a b : ℤ}

lemma smooth_char_zero [CharZero F] (h : 4*a^3 + 27*b^2 ≠ 0) : Smooth a b F := by
  rw [Smooth, Int.cast_ne_zero]
  exact mul_ne_zero (by decide) h

lemma discriminant_cast (a b) :
    (discriminant a b : F) = -16*(4*(a:F)^3 + 27*(b:F)^2) := by
  simp [discriminant]

lemma Smooth.two (h : Smooth a b F) : (2:F) ≠ 0 := by
  rw [Smooth,discriminant_cast, show (16:F) = 2^4 by ring] at h
  intro e
  rw [e] at h
  simp at h

lemma Smooth.disc (h : Smooth a b F) : 4*(a:F)^3 + 27*(b:F)^2 ≠ 0 := by
  rw [Smooth,discriminant_cast] at h
  exact right_ne_zero_of_mul h

lemma Smooth.map_iff (j : F →+* K) : Smooth a b K ↔ Smooth a b F := by
  rw [Smooth,Smooth,←map_intCast j]
  exact map_ne_zero_iff _ j.injective

def On (a b : ℤ) (x y : F) := y^2 = x^3 + a*x + b

namespace On

variable {x y : F}

lemma map_iff (j : F →+* K) : On a b (j x) (j y) ↔ On a b x y := by
  unfold On
  rw [←map_intCast j a,←map_intCast j b, ←map_pow, ←map_pow, ←map_mul, ←map_add, ←map_add,
    j.injective.eq_iff]

lemma map (h : On a b x y) (j : F →+* K) : On a b (j x) (j y) :=
  (map_iff j).mpr h

lemma discriminant_expansion (h : On a b x y) :
    let d := 3*x^2 + a
    (discriminant a b : F) =
      d^2 * (16*((3*x)^2-4*d)) +
        (2*y)^2 * (4*(-4*(3*x)^3-27*y^2+18*(3*x)*d)) := by
  dsimp only
  rw [discriminant_cast,mul_pow 2 y, h]
  ring

lemma smooth (h : On a b x y) (s : Smooth a b F) :
    3*x^2+a ≠ 0 ∨ 2*y ≠ 0 := by
  by_contra! hh
  exact s (by rw [h.discriminant_expansion,hh.1,hh.2]; ring)

end On

/-- Symmetric and division-free chord slope equations, integral in all
variables, also valid when the points coincide. -/
structure Slope (a : ℤ) (x y u v m : F) : Prop where
  slope : m * (x-u) = y-v
  dual : m * (y+v) = x^2 + x*u + u^2 + a

structure Chord (a : ℤ) (x y u v X Y m : F) : Prop extends Slope a x y u v m where
  sum : X = m^2 - x - u
  last : Y = m*(x-X) - y

namespace Slope

variable {x y u v m n : F}

lemma of_ne (hxy : On a b x y) (huv : On a b u v) (h : x ≠ u)
    (hm : m*(x-u) = y-v) : Slope a x y u v m := by
  refine ⟨hm, mul_right_cancel₀ (sub_ne_zero.mpr h) ?_⟩
  unfold On at *
  linear_combination hxy - huv + (y+v)*hm

lemma self (hm : m*(2*y) = 3*x^2 + a) : Slope a x y x y m :=
  ⟨by ring, by linear_combination hm⟩

lemma nonvertical (h : Slope a x y u v m) (s : Smooth a b F) (hxy : On a b x y) :
    x ≠ u ∨ y + v ≠ 0 := by
  by_contra! hh
  rcases hh with ⟨rfl,e⟩
  have yv : y = v := sub_eq_zero.mp (by rw [←h.slope];ring)
  rcases hxy.smooth s with hz|hz
  · apply hz
    linear_combination -h.dual + m * e
  · exact hz (by linear_combination yv + e)

lemma unique (h : Slope a x y u v m) (h' : Slope a x y u v n) (s : Smooth a b F)
    (hxy : On a b x y) : m = n := by
  rcases h.nonvertical s hxy with ne|ne
  · exact mul_right_cancel₀ (sub_ne_zero.mpr ne) (h.slope.trans h'.slope.symm)
  · exact mul_right_cancel₀ ne (h.dual.trans h'.dual.symm)

end Slope

namespace Chord

variable {x y u v X Y m : F}

lemma map (h : Chord a x y u v X Y m) (j : F →+* K) :
    Chord a (j x) (j y) (j u) (j v) (j X) (j Y) (j m) :=
  ⟨⟨by simpa using congrArg j h.slope, by simpa using congrArg j h.dual⟩,
   by simpa using congrArg j h.sum, by simpa using congrArg j h.last⟩

lemma pair (h : Chord a x y u v X Y m) :
    x*u+u*X+X*x = a-2*m*(y-m*x) := by
  rw [h.sum]
  linear_combination h.dual - m*h.slope

lemma prod (h : Chord a x y u v X Y m) (hxy : On a b x y) :
    x*u*X = (y-m*x)^2 - b := by
  unfold On at hxy
  linear_combination x*h.pair - hxy - x^2*h.sum

end Chord

/-- Coordinates on the group of points of a smooth short curve.
Used over ℂ, ℚ and residue fields. -/
structure Curve (a b : ℤ) (F G : Type*) [Field F] [AddCommGroup G] where
  smooth : Smooth a b F
  x : G → F
  y : G → F
  x0 : x 0 = 0
  y0 : y 0 = 0
  on : ∀ {P}, P ≠ 0 → On a b (x P) (y P)
  exists_pt : ∀ {u v}, On a b u v → ∃ P, P ≠ 0 ∧ x P = u ∧ y P = v
  inj : ∀ {P Q}, P ≠ 0 → Q ≠ 0 → x P = x Q → y P = y Q → P = Q
  x_neg : ∀ P, x (-P) = x P
  y_neg : ∀ P, y (-P) = -y P
  add : ∀ {P Q}, P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 → ∃ m,
    Chord a (x P) (y P) (x Q) (y Q) (x (P+Q)) (y (P+Q)) m

namespace Curve

attribute [simp] x0 y0 x_neg y_neg

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable (E : Curve a b F G)

lemma ext {P Q} (h : P = 0 ↔ Q = 0) (hx : E.x P = E.x Q) (hy : E.y P = E.y Q) :
    P = Q := by
  by_cases hp : P = 0
  · exact hp.trans (h.mp hp).symm
  exact E.inj hp (h.not.mp hp) hx hy

lemma add_of_chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) {X Y m}
    (h : Chord a (E.x P) (E.y P) (E.x Q) (E.y Q) X Y m) :
    P+Q ≠ 0 ∧ E.x (P+Q) = X ∧ E.y (P+Q) = Y := by
  have ne : P+Q ≠ 0 := by
    intro eq
    have := h.nonvertical E.smooth (E.on hp)
    rw [eq_neg_of_add_eq_zero_left eq] at this
    simp at this
  obtain ⟨n,c⟩ := E.add hp hq ne
  have mn := h.unique c.toSlope E.smooth (E.on hp)
  subst n
  have e := c.sum.trans h.sum.symm
  exact ⟨ne,e,by rw [c.last,h.last,e]⟩

lemma x_eq_iff {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) : E.x P = E.x Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro eq
    have sy : E.y P ^ 2 = E.y Q ^ 2 := by
      rw [show E.y P ^ 2 = _ from E.on hp, show E.y Q ^ 2 = _ from E.on hq,eq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sy with e|e
    · exact .inl (E.inj hp hq eq e)
    · exact .inr (E.inj hp (by simpa) (by simpa) (by simpa))
  · rintro (rfl|rfl) <;> simp

lemma y_eq_zero (P) : E.y P = 0 ↔ P + P = 0 := by
  constructor
  · intro e
    rw [←neg_eq_iff_add_eq_zero]
    exact E.ext (by simp) (by simp) (by simp [e])
  · intro h
    have : E.y P = -E.y P := (congrArg E.y (eq_neg_of_add_eq_zero_left h)).trans (E.y_neg P)
    exact (mul_eq_zero_iff_left E.smooth.two).mp (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp this)

def mkPt {x y : F} (h : On a b x y) : G :=
  (E.exists_pt h).choose

@[simp] lemma mkPt_ne {x y} (h : On a b x y) : E.mkPt h ≠ 0 := (E.exists_pt h).choose_spec.1
@[simp] lemma x_mkPt {x y} (h : On a b x y) : E.x (E.mkPt h) = x := (E.exists_pt h).choose_spec.2.1
@[simp] lemma y_mkPt {x y} (h : On a b x y) : E.y (E.mkPt h) = y := (E.exists_pt h).choose_spec.2.2

variable (D : Curve a b K H) (j : F →+* K)

lemma exists_map : ∃ f : G →+ H, ∀ P,
    (f P = 0 ↔ P = 0) ∧ D.x (f P) = j (E.x P) ∧ D.y (f P) = j (E.y P) := by
  classical
  let f := fun P ↦ if h : P ≠ 0 then D.mkPt ((E.on h).map j) else 0
  have f0 : f 0 = 0 := by simp [f]

  have ne (P) : f P = 0 ↔ P = 0 := by
    by_cases h : P = 0 <;> simp [f,h]
  have x (P) : D.x (f P) = j (E.x P) := by
    by_cases h : P = 0 <;> simp [f,h]
  have y (P) : D.y (f P) = j (E.y P) := by
    by_cases h : P = 0 <;> simp [f,h]
  refine ⟨⟨⟨f,f0⟩,?_⟩, fun P ↦ ⟨ne P,x P,y P⟩⟩
  intro P Q
  change f (P+Q) = f P + f Q
  rcases eq_or_ne P 0 with rfl|hp
  · simp [f0]
  rcases eq_or_ne Q 0 with rfl|hq
  · simp [f0]
  by_cases h : P+Q = 0
  · rw [h,f0, eq_comm, ←eq_neg_iff_add_eq_zero,eq_neg_of_add_eq_zero_left h]
    exact D.ext (by simp [ne]) (by simp [x]) (by simp [y])
  obtain ⟨m,c⟩ := E.add hp hq h
  have cj := c.map j
  simp only [←x,←y] at cj
  obtain ⟨n,ex,ey⟩ := D.add_of_chord ((ne P).not.mpr hp) ((ne Q).not.mpr hq) cj
  exact (D.inj n ((ne _).not.mpr h) ex ey).symm

def map : G →+ H := (E.exists_map D j).choose

@[simp] lemma map_zero_iff (P) : E.map D j P = 0 ↔ P = 0 :=
  ((E.exists_map D j).choose_spec P).1

@[simp] lemma x_map (P) : D.x (E.map D j P) = j (E.x P) :=
  ((E.exists_map D j).choose_spec P).2.1

@[simp] lemma y_map (P) : D.y (E.map D j P) = j (E.y P) :=
  ((E.exists_map D j).choose_spec P).2.2

lemma map_injective : Function.Injective (E.map D j) :=
  (injective_iff_map_eq_zero _).mpr fun P ↦ (E.map_zero_iff D j P).mp

lemma mem_range (P) : (∃ Q, E.map D j Q = P) ↔
    (∃ x, j x = D.x P) ∧ (∃ y, j y = D.y P) := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨⟨_,(E.x_map ..).symm⟩,⟨_,(E.y_map ..).symm⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    rcases eq_or_ne P 0 with rfl|hp
    · exact ⟨0,by simp⟩
    have h : On a b x y := (On.map_iff j).mp (by rw [hx,hy]; exact D.on hp)
    exact ⟨E.mkPt h, D.inj (by simp) hp (by simp [hx]) (by simp [hy])⟩

end Curve
end OAI.NumberTheory.RankCircuits.EC
