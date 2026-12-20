module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/- The affine points and their additive group come from Mathlib. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

/-- Points on the smooth locus, including infinity. -/
def Pt (E : WeierstrassCurve F) := E.toAffine.Point

namespace Pt
open Affine

open scoped Classical in
instance : AddCommGroup (Pt E) := inferInstanceAs (AddCommGroup E.toAffine.Point)

def x : Pt E → F
  | Point.zero => 0
  | Point.some u _ _ => u

def y : Pt E → F
  | Point.zero => 0
  | Point.some _ v _ => v

@[simp] lemma x_zero : (0 : Pt E).x = 0 := rfl
@[simp] lemma y_zero : (0 : Pt E).y = 0 := rfl

variable {u v : F} {P Q : Pt E}

/-- Constructor on a general Weierstrass curve. -/
def ofNS (h : E.toAffine.Nonsingular u v) : Pt E :=
  Point.some u v h

@[simp] lemma x_ofNS (h : E.toAffine.Nonsingular u v) : (ofNS h).x = u := rfl
@[simp] lemma y_ofNS (h : E.toAffine.Nonsingular u v) : (ofNS h).y = v := rfl
@[simp] lemma ofNS_ne (h : E.toAffine.Nonsingular u v) : ofNS h ≠ 0 := Point.some_ne_zero h

lemma ns (hp : P ≠ 0) : E.toAffine.Nonsingular P.x P.y := by
  rcases P with _ | ⟨_,_,h⟩
  · exact (hp rfl).elim
  · exact h

lemma ofNS_ns (hp : P ≠ 0) : ofNS (ns hp) = P := by
  cases P
  · exact (hp rfl).elim
  · rfl

lemma eqn (hp : P ≠ 0) :
    P.y^2 + E.a₁*P.x*P.y + E.a₃*P.y = P.x^3 + E.a₂*P.x^2 + E.a₄*P.x + E.a₆ :=
  (equation_iff ..).mp (ns hp).1

section
variable (E) [E.IsElliptic]

def mk (u v : F)
    (h : v^2 + E.a₁*u*v + E.a₃*v = u^3 + E.a₂*u^2 + E.a₄*u + E.a₆) : Pt E :=
  ofNS (equation_iff_nonsingular.mp ((equation_iff ..).mpr h))

variable (u v) (h : v^2 + E.a₁*u*v + E.a₃*v = u^3 + E.a₂*u^2 + E.a₄*u + E.a₆)
@[simp] lemma mk_ne : mk E u v h ≠ 0 := ofNS_ne _
@[simp] lemma x_mk : (mk E u v h).x = u := rfl
@[simp] lemma y_mk : (mk E u v h).y = v := rfl
end

lemma eq_of_xy (hp : P ≠ 0) (hq : Q ≠ 0) (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  rw [← ofNS_ns hp, ← ofNS_ns hq]
  change Point.some _ _ (ns hp) = Point.some _ _ (ns hq)
  rw [Point.some.injEq]
  exact ⟨hx, hy⟩

lemma ext (hz : P = 0 ↔ Q = 0) (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  by_cases hp : P = 0
  · exact hp.trans (hz.mp hp).symm
  exact eq_of_xy hp (hz.not.mp hp) hx hy

lemma x_eq_iff (hp : P ≠ 0) (hq : Q ≠ 0) : P.x = Q.x ↔ P = Q ∨ P = -Q := by
  rw [← ofNS_ns hp, ← ofNS_ns hq]
  exact Point.X_eq_iff

@[simp] lemma x_neg (P : Pt E) : (-P).x = P.x := by cases P <;> rfl

lemma y_neg (hp : P ≠ 0) : (-P).y = -P.y - E.a₁ * P.x - E.a₃ := by
  rw [← ofNS_ns hp]; rfl

lemma add_eq_zero_iff (hp : P ≠ 0) (hq : Q ≠ 0) :
    P + Q = 0 ↔ P.x = Q.x ∧ P.y = -Q.y - E.a₁ * Q.x - E.a₃ := by
  rw [add_eq_zero_iff_eq_neg, ← y_neg hq, ← x_neg Q]
  exact ⟨fun h => ⟨congrArg x h, congrArg y h⟩,
    fun h => eq_of_xy hp (neg_ne_zero.mpr hq) h.1 h.2⟩

def dx (P : Pt E) : F := 3*P.x^2 + 2*E.a₂*P.x + E.a₄ - E.a₁*P.y
def dy (P : Pt E) : F := 2*P.y + E.a₁*P.x + E.a₃

lemma gradient (hp : P ≠ 0) : P.dx ≠ 0 ∨ P.dy ≠ 0 := by
  rcases ((nonsingular_iff' ..).mp (ns hp)).2 with h | h
  · exact .inl (sub_ne_zero.mpr (sub_ne_zero.mp h).symm)
  · exact .inr h

lemma dy_eq_sub (hp : P ≠ 0) : P.dy = P.y - (-P).y := by rw [dy, y_neg hp]; ring

lemma dy_eq_zero_iff (hp : P ≠ 0) : P.dy = 0 ↔ P + P = 0 := by
  rw [dy_eq_sub hp, sub_eq_zero, y_neg hp, add_eq_zero_iff hp hp, and_iff_right rfl]

/-! ## Chords -/

/-- A nonvertical chord (or tangent if P = Q) of slope m. -/
structure Chord (P Q : Pt E) (m : F) : Prop where
  left : P ≠ 0
  right : Q ≠ 0
  through : m * (P.x - Q.x) = P.y - Q.y
  cross : m * (P.y + Q.y + E.a₁*P.x + E.a₃) =
    P.x^2 + P.x*Q.x + Q.x^2 + E.a₂*(P.x + Q.x) + E.a₄ - E.a₁*Q.y

namespace Chord
variable {m n : F}

lemma secant (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P.x ≠ Q.x)
    (hm : m * (P.x - Q.x) = P.y - Q.y) : Chord P Q m := by
  refine ⟨hp,hq,hm,mul_right_cancel₀ (sub_ne_zero.mpr hne) ?_⟩
  rw [mul_right_comm, hm]
  linear_combination eqn hp - eqn hq

lemma tangent_iff (hp : P ≠ 0) : Chord P P m ↔ m * P.dy = P.dx := by
  unfold dx dy
  refine ⟨fun h => ?_, fun ht => ⟨hp,hp,by simp,?_⟩⟩
  · linear_combination h.cross
  · linear_combination ht

lemma tangent (hp : P ≠ 0) (ht : m * P.dy = P.dx) : Chord P P m :=
  (tangent_iff hp).mpr ht

lemma tangent_eq (h : Chord P P m) : m * P.dy = P.dx :=
  (tangent_iff h.left).mp h

lemma eq_of_x (h : Chord P Q m) (hx : P.x = Q.x) : P = Q :=
  eq_of_xy h.left h.right hx (sub_eq_zero.mp (by rw [← h.through, hx, sub_self, mul_zero]))

lemma ne (h : Chord P Q m) : P + Q ≠ 0 := by
  intro hz
  obtain rfl := h.eq_of_x ((add_eq_zero_iff h.left h.right).mp hz).1
  have hy := (dy_eq_zero_iff h.left).mpr hz
  apply (gradient h.left).elim
  · intro hx; apply hx; rw [← h.tangent_eq, hy, mul_zero]
  · exact fun h => h hy

lemma unique (h : Chord P Q m) (h' : Chord P Q n) : m = n := by
  by_cases hx : P.x = Q.x
  · obtain rfl := h.eq_of_x hx
    exact mul_right_cancel₀ ((dy_eq_zero_iff h.left).not.mpr h.ne)
      (h.tangent_eq.trans h'.tangent_eq.symm)
  · exact mul_right_cancel₀ (sub_ne_zero.mpr hx) (h.through.trans h'.through.symm)

lemma symm (h : Chord P Q m) : Chord Q P m := by
  refine ⟨h.right,h.left,?_,?_⟩
  · linear_combination -h.through
  · linear_combination h.cross - E.a₁ * h.through

end Chord

open scoped Classical in
/-- Slopes. Use under `P, Q, P+Q ≠ 0`. -/
def slope (P Q : Pt E) : F := E.toAffine.slope P.x Q.x P.y Q.y

private lemma not_opp (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    ¬(P.x = Q.x ∧ P.y = E.toAffine.negY Q.x Q.y) :=
  (add_eq_zero_iff hp hq).not.mp ha

lemma chord (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) : Chord P Q (slope P Q) := by
  classical
  unfold slope
  by_cases hx : P.x = Q.x
  · obtain rfl := ((x_eq_iff hp hq).mp hx).resolve_right
      (add_eq_zero_iff_eq_neg.not.mp ha)
    apply Chord.tangent hp
    have hy : P.y ≠ E.toAffine.negY P.x P.y := fun h => not_opp hp hq ha ⟨rfl,h⟩
    rw [slope_of_Y_ne rfl hy, dy_eq_sub hp, y_neg hp]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
  · apply Chord.secant hp hq hx
    rw [slope_of_X_ne hx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)

lemma exists_chord (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    ∃ m, Chord P Q m := ⟨_, chord hp hq ha⟩

open scoped Classical in
private lemma add_def (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    P + Q = ofNS (nonsingular_add (ns hp) (ns hq) (not_opp hp hq ha)) := by
  calc P + Q = ofNS (ns hp) + ofNS (ns hq) := by rw [ofNS_ns hp, ofNS_ns hq]
       _ = _ := Point.add_some (not_opp hp hq ha)

namespace Chord
variable {m : F}

lemma eq_slope (h : Chord P Q m) : m = slope P Q :=
  h.unique (chord h.left h.right h.ne)

lemma x_add (h : Chord P Q m) :
    (P + Q).x = m^2 + E.a₁*m - E.a₂ - P.x - Q.x := by
  rw [h.eq_slope, add_def h.left h.right h.ne]
  rfl

lemma y_add (h : Chord P Q m) :
    (P + Q).y = -(m*((P+Q).x - P.x) + P.y) - E.a₁*(P+Q).x - E.a₃ := by
  rw [h.eq_slope, add_def h.left h.right h.ne]
  rfl

lemma third (h : Chord P Q m) : (-(P+Q)).y = m*((P+Q).x - P.x) + P.y := by
  rw [y_neg h.ne, h.y_add]; ring

lemma derivative (h : Chord P Q m) :
    (P.x-Q.x) * (P.x-(P+Q).x) = P.dx - m*P.dy := by
  rw [dx, dy, h.x_add]
  linear_combination h.cross - (m + E.a₁)*h.through

end Chord

-- Finite when field finite.
instance [Finite F] : Finite (Pt E) :=
  Finite.of_equiv (Option {xy : F × F // E.toAffine.Nonsingular xy.1 xy.2})
    E.toAffine.nonsingularPointEquiv.symm

end Pt
end OAI.NumberTheory.RankCircuits.XL.Reef
