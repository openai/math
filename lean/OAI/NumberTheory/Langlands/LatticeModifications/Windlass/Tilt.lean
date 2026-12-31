module

public import OAI.NumberTheory.Langlands.Peg

/-!
# A column shear in the divided edge group

Copy the off-diagonal part of one column of an edge group element onto
the identity. This operation preserves the divided equations. Its
image under any character is trivial
(if one is a sum of two units), by conjugation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Step Step.Edge Gauge _root_.Matrix

variable {n : ℕ} {E A : Type} [CommRing A] [DecidableEq E] {s : Step n E} {t : A}

variable (e : E) (i : Fin n)

/-- Off-diagonal column. -/
def barb (x : Gauge n E A) : MatFamily n E A :=
  fun f => .of fun j k =>
    if f = e ∧ j ≠ i ∧ k = i then matrix x f j k else 0

lemma barb_mul (x : Gauge n E A) (Y : MatFamily n E A) (f : E) (j k) :
    (barb e i x * Y) f j k =
      barb e i x f j i * Y f i k := by
  rw [Pi.mul_apply, mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    simp [barb, hl]
  · simp

lemma barb_square (x : Gauge n E A) :
    barb e i x * barb e i x = 0 := by
  ext f j k; rw [barb_mul]; simp [barb]

def tipped (x : Gauge n E A) : Gauge n E A :=
  ofMatrix (1 + barb e i x) (1 - barb e i x)
    (by simp [mul_sub, add_mul, barb_square])
    (by simp [mul_add, sub_mul, barb_square])

lemma matrix_tipped (x : Gauge n E A) :
    matrix (tipped e i x) = 1 + barb e i x := rfl

lemma tipped_conjugate (x : Gauge n E A) (u : Aˣ) :
    matrix ((peg e i u)⁻¹ * tipped e i x * peg e i u) =
      1 + u.val • barb e i x := by
  rw [mul_assoc, map_mul]
  have h : matrix (tipped e i x * peg e i u) =
      matrix (peg e i u) * (1 + u.val • barb e i x) := by
    rw [map_mul, matrix_tipped, mul_add, add_mul, mul_one, one_mul]
    congr 1
    ext f j k
    simp only [Pi.mul_apply, Pi.smul_apply, matrix_peg,
      mul_diagonal, diagonal_mul, smul_apply]
    by_cases h : f = e ∧ j ≠ i ∧ k = i
    · rcases h with ⟨rfl, hj, rfl⟩
      simp [hj, mul_comm]
    · simp [barb, h]
  rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

lemma tipped_split (x : Gauge n E A) (u v : Aˣ) (h : u.val + v.val = 1) :
    ((peg e i u)⁻¹ * tipped e i x * peg e i u) *
    ((peg e i v)⁻¹ * tipped e i x * peg e i v) = tipped e i x := by
  apply matrix_injective
  rw [map_mul, tipped_conjugate, tipped_conjugate, matrix_tipped, mul_add,
    mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, barb_square,
    smul_zero, smul_zero, add_zero, add_assoc, ← add_smul, h, one_smul]

/-- Column shear on an edge. -/
def tilt (x : s.Edge t) : s.Edge t :=
  .mk (tipped e i (src x)) (tipped e i (dst x)) <| by
    rw [across_iff_entries]
    intro f j k
    simp only [matrix_tipped, Pi.add_apply, Pi.one_apply, Matrix.add_apply,
      one_apply, barb, of_apply]
    by_cases h : f = e ∧ j ≠ i ∧ k = i
    · have hj : j ≠ k := h.2.2.symm ▸ h.2.1
      simp only [ite_eq_left h, ite_eq_right hj, zero_add]
      exact s.across_iff_entries.mp x.across f j k
    · simp only [ite_eq_right h, add_zero]
      by_cases hj : j = k
      · subst k; simp
      · simp [hj]

/-- One splits as a sum of two units. -/
def SplitsOne (A : Type) [CommRing A] : Prop :=
  ∃ u v : Aˣ, u.val + v.val = 1

lemma SplitsOne.map {B : Type} [CommRing B] (h : SplitsOne A) (f : A →+* B) :
    SplitsOne B := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨Units.map f.toMonoidHom u, Units.map f.toMonoidHom v,
    (map_add f _ _).symm.trans ((congrArg f e).trans (map_one f))⟩

lemma tilt_trivial {H : Type} [CommGroup H] (χ : s.Edge t →* H)
    (hs : SplitsOne A) (x : s.Edge t) :
    χ (tilt e i x) = 1 := by
  obtain ⟨u,v,h⟩ := hs
  let c (u : Aˣ) := (screw s t e i u)⁻¹ * tilt e i x * screw s t e i u
  have eq : c u * c v = tilt e i x :=
    Edge.ext (tipped_split e i (src x) u v h) (tipped_split e i (dst x) u v h)
  have hc (u) : χ (c u) = χ (tilt e i x) := by
    unfold c
    rw [map_mul, map_mul, map_inv, mul_comm _ (χ (tilt e i x)), inv_mul_cancel_right]
  replace eq := congrArg χ eq
  rw [map_mul, hc, hc] at eq
  exact mul_left_cancel (eq.trans (mul_one _).symm)

def either : Bool → s.Edge t →* MatFamily n E A
  | false => matrix.comp src
  | true => matrix.comp dst

omit [DecidableEq E] in
lemma either_pivot (x : s.Edge t) (b : Bool) :
    either b x e i i = matrix (src x) e i i := by
  cases b
  · rfl
  change matrix (dst x) _ _ _ = _
  have h := s.across_iff_entries.mp x.across e i i
  by_cases hi : s.High e i
  · simpa [hi] using h.2.symm
  · simpa [hi] using h.1

lemma either_screw (u : Aˣ) (b : Bool) (f) :
    either b (screw s t e i u) f =
      diagonal (fun k => if f = e ∧ k = i then u.val else 1) := by
  cases b <;> exact matrix_peg ..

lemma either_tilt (x : s.Edge t) (b : Bool) (f) (j k) :
    either b (tilt e i x) f j k =
      (if j = k then 1 else 0) +
      (if f = e ∧ j ≠ i ∧ k = i then either b x f j k else 0) := by
  cases b <;> rfl

lemma src_tilt (x : s.Edge t) :
    matrix (src (tilt e i x)) = 1 + barb e i (src x) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
