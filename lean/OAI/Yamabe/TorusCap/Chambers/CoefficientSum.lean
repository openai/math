module

public import OAI.Yamabe.TorusCap.Chambers.Labels
import OAI.Yamabe.TorusCap.Chambers.HalfTurnLattice

/-!
Reflecting the half-turn lattice converts the weighted sum over labels into a sum of cubes.
-/

namespace OAI

namespace Yamabe.TorusCap.Chambers

namespace LatticeCount
open HalfTurnLattice

variable {p : ℕ}

def NonzeroRegion (p : ℕ) (x : Point) : Prop :=
  |x.d| < x.a ∧ x.a + |x.d| < 2 * x.b ∧ x.a + |x.d| < 2 * p - 2 * x.b ∧
  x.b - x.a < x.c ∧ x.c < x.b + x.a

/-- SignedRegion version: C can be negative. Only its upper bound need be recorded:
the lower bound by `-p/2` and the box constraints for other coordinates
follow from `NonzeroRegion`. -/
def SignedRegion (p : ℕ) (x : Point) : Prop :=
  (Parity x ∧ NonzeroRegion p x) ∧ 2 * x.c ≤ p

theorem live_angle (hp : 0 < p) (x : Point) :
    NonzeroChamber (angle p x) ↔ NonzeroRegion p x := by
  dsimp [NonzeroChamber, NonzeroRegion, angle]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * p by positivity)]
  field_simp
  norm_cast
  omega

theorem lt_degreeCoefficient (hp : 0 < p) (x : Point) (i : ℕ) :
    i < degreeCoefficient (angle p x) ↔ NonzeroRegion p x ∧
      (i = 0 ∨ i = 1 ∧ 0 < x.c ∧ x.c < x.a - x.b) := by
  have h :
      (0 < angle p x 2 ∧ angle p x 2 < angle p x 0 - angle p x 1) ↔
      (0 < x.c ∧ x.c < x.a - x.b) := by
    dsimp [angle]
    field_simp
    norm_cast
    omega
  classical
  simp only [degreeCoefficient, live_angle hp, h]
  by_cases hl : NonzeroRegion p x
  · rw [ite_eq_left hl, and_iff_right hl]
    split_ifs <;> omega
  · simp [hl]

/-!
## From coefficients to signed points

A label has as many copies as its coefficient. For a doubled label the second
copy reflects the third coordinate, giving a bijection with the signed region.
-/

abbrev LabelCopy (p : ℕ) := (x : {x // Label p x}) × Fin (degreeCoefficient (angle p x.val))

def sign (x : Point) (i : ℕ) : Point :=
  {x with c := if i = 0 then x.c else -x.c}

def unsigned (y : Point) : Point := {y with c := |y.c|}

def signIndex (y : Point) : ℕ := if y.c < 0 then 1 else 0

theorem sign_unsigned (y : Point) : sign (unsigned y) (signIndex y) = y := by
  refine Point.ext rfl rfl ?_ rfl
  dsimp [sign, unsigned, signIndex]
  by_cases h : y.c < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

theorem unsigned_sign (x : Point) (hx : 0 ≤ x.c) (i : ℕ) :
    unsigned (sign x i) = x := by
  refine Point.ext rfl rfl ?_ rfl
  dsimp [unsigned, sign]
  rw [abs_eq_max_neg]
  omega

theorem lt_degreeCoefficient_sign (hp : 0 < p) (x : Point) (hx : 0 ≤ x.c) (i : ℕ) :
    i < degreeCoefficient (angle p x) ↔ NonzeroRegion p (sign x i) ∧ signIndex (sign x i) = i := by
  have hd := abs_nonneg x.d
  rw [lt_degreeCoefficient hp]
  dsimp [NonzeroRegion, sign, signIndex]
  split_ifs <;> omega

theorem signed_unsigned {y : Point} (hy : SignedRegion p y) : Label p (unsigned y) := by
  rcases hy with ⟨⟨hp, hl⟩, hc⟩
  constructor
  · dsimp [Parity, unsigned] at *
    rw [abs_eq_max_neg]
    omega
  · have hd := abs_nonneg y.d
    unfold NonzeroRegion at hl
    dsimp [Box, unsigned]
    rw [abs_eq_max_neg]
    omega

theorem signed_sign (x : Point) (hx : Label p x) (i : ℕ) (h : NonzeroRegion p (sign x i)) :
    SignedRegion p (sign x i) := by
  rcases hx with ⟨hp, _, _, hc, _⟩
  refine ⟨⟨?_, h⟩, ?_⟩
  · unfold Parity at hp
    dsimp [Parity, sign]
    omega
  · dsimp [sign]
    omega

theorem labelCopy_ext (x y : LabelCopy p)
    (h : x.1.val = y.1.val) (hi : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨_, _⟩, _, _⟩
  rcases y with ⟨⟨_, _⟩, _, _⟩
  cases h
  cases hi
  rfl

def toSignedRegion (hp : 0 < p) : LabelCopy p ≃ {x // SignedRegion p x} where
  toFun t :=
    ⟨_, signed_sign _ t.1.property _
      ((lt_degreeCoefficient_sign hp _ t.1.property.2.2.2.1.1 _).mp t.2.isLt).1⟩
  invFun y :=
    ⟨⟨_, signed_unsigned y.property⟩, signIndex y.val,
      (lt_degreeCoefficient_sign hp _ (abs_nonneg _) _).mpr (by rw [sign_unsigned]; exact ⟨y.property.1.2, rfl⟩)⟩
  left_inv t :=
    labelCopy_ext _ _ (unsigned_sign _ t.1.property.2.2.2.1.1 _)
      ((lt_degreeCoefficient_sign hp _ t.1.property.2.2.2.1.1 _).mp t.2.isLt).2
  right_inv y := Subtype.ext (sign_unsigned y.val)

theorem finsum_eq_card (k : ℕ) :
    ∑ᶠ t : labelsNew k, degreeCoefficient t = Nat.card {x // SignedRegion (Slope.new k).multiplicity x} := by
  let p := (Slope.new k).multiplicity
  have hp : 0 < p := p_pos k
  rw [← Nat.card_congr (toSignedRegion hp), labelsNew_image,
      ← finsum_comp_equiv (Equiv.Set.image _ _ (angle_injective hp))]
  let : Fintype {x // Label p x} := (finite_label p).fintype
  change ∑ᶠ x : {x // Label p x}, degreeCoefficient (angle p x.val) = _
  rw [finsum_eq_sum_of_fintype, Nat.card_sigma]
  simp only [Nat.card_fin]

/-! ## Reflection

For the reflection on points satisfying parity and the live inequalities,
consider two fundamental domains. SignedRegion points constitute the one cut out
by the upper bound on C; we switch to the one with the bound on B instead.
-/

def reflect (p : ℕ) (x : Point) : Point :=
  {x with b := p - x.b, c := p - x.c}

def Region (p : ℕ) (x : Point) : Prop :=
  (Parity x ∧ NonzeroRegion p x) ∧ 2 * x.b ≤ p

theorem reflect_mem (x : Point) (h : Parity x ∧ NonzeroRegion p x) :
    Parity (reflect p x) ∧ NonzeroRegion p (reflect p x) := by
  unfold Parity NonzeroRegion at h
  dsimp [Parity, NonzeroRegion, reflect]
  omega

def equivOfInvolution {α : Type} (f : α → α) (hf : Function.Involutive f)
    (D P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hD : ∀ x, D x → D (f x)) (hP : ∀ x, P (f x) ↔ ¬ P x) (hQ : ∀ x, Q (f x) ↔ ¬ Q x) :
    {x // D x ∧ P x} ≃ {x // D x ∧ Q x} where
  toFun x :=
    if h : Q x then ⟨x, x.property.1, h⟩
    else ⟨f x, hD _ x.property.1, (hQ _).mpr h⟩
  invFun x :=
    if h : P x then ⟨x, x.property.1, h⟩
    else ⟨f x, hD _ x.property.1, (hP _).mpr h⟩
  left_inv := by
    rintro ⟨x, _, hx⟩
    by_cases h : Q x <;> simp [h, hx, hP, hf _]
  right_inv := by
    rintro ⟨x, _, hx⟩
    by_cases h : P x <;> simp [h, hx, hQ, hf _]

def toRegion (ho : p % 2 = 1) : {x // SignedRegion p x} ≃ {x // Region p x} :=
  equivOfInvolution (reflect p) (by intro x; simp [reflect])
    (fun x => Parity x ∧ NonzeroRegion p x) (fun x => 2 * x.c ≤ p) (fun x => 2 * x.b ≤ p)
    reflect_mem
    (by intro x; dsimp [reflect]; omega)
    (by intro x; dsimp [reflect]; omega)

/-! ## Counting the region

Slices indexed by `b` in `1..p/2`.

* Conditions on (a,d): `0 < a ± d < 2b` with odd parity.
  Write `a+d = 2u+1`, `a-d = 2(b-v)-1`. Thus `u,v` each in `0..b-1`;
  `a=u+(b-v)`, `d=u+v+1-b`.
* Conditions on c: precisely the `a` step-two choices
  `b-a+1+2i` where `0 ≤ i < a`.

Thus count the slice by summing `u+(b-v)`.
-/

abbrev Choices (p : ℕ) :=
  (n : Fin (p / 2)) ×
  (u : Fin (n.val + 1)) ×
  (v : Fin (n.val + 1)) ×
  Fin (u.val + (n.val + 1 - v.val))

def point (n u v i : ℕ) : Point :=
  let b : ℤ := n + 1
  let a : ℤ := u + (b - v)
  ⟨a, b, b - a + 1 + 2 * i, (u : ℤ) + v + 1 - b⟩

def ofCoordinates : Choices p → {x // Region p x}
  | ⟨n, u, v, i⟩ => ⟨point n u v i, by
      dsimp [point, Region, NonzeroRegion, Parity]
      rw [abs_eq_max_neg]
      omega⟩

theorem point_injective {n u v i n' u' v' i' : ℕ} (h : point n u v i = point n' u' v' i') :
    n = n' ∧ u = u' ∧ v = v' ∧ i = i' := by
  simp only [point, Point.mk.injEq] at h
  omega

theorem exists_point (x : Point) (hx : Region p x) :
    ∃ n u v i : ℕ, n < p / 2 ∧ u < n + 1 ∧ v < n + 1 ∧ i < u + (n + 1 - v) ∧
      point n u v i = x := by
  unfold Region NonzeroRegion Parity at hx
  have hd := abs_le.mp (le_refl |x.d|)
  have cast (z : ℤ) (hz : 0 ≤ z) : ∃ w : ℕ, (w : ℤ) = z :=
    ⟨z.toNat, Int.toNat_of_nonneg hz⟩
  obtain ⟨n, hn⟩ := cast (x.b - 1) (by omega)
  obtain ⟨u, hu⟩ := cast ((x.a + x.d - 1) / 2) (by omega)
  obtain ⟨v, hv⟩ := cast (x.b - (x.a - x.d + 1) / 2) (by omega)
  obtain ⟨i, hi⟩ := cast ((x.c - x.b + x.a - 1) / 2) (by omega)
  refine ⟨n, u, v, i, ?_⟩
  rw [Point.ext_iff]
  dsimp [point]
  omega

theorem card_region (p : ℕ) :
    Nat.card {x // Region p x} = Nat.card (Choices p) := by
  refine (Nat.card_congr (Equiv.ofBijective ofCoordinates ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ h
    rcases point_injective (congrArg Subtype.val h) with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · rintro ⟨x, hx⟩
    obtain ⟨n, u, v, i, hn, hu, hv, hi, rfl⟩ := exists_point x hx
    exact ⟨⟨⟨n, hn⟩, ⟨u, hu⟩, ⟨v, hv⟩, i, hi⟩, rfl⟩

theorem cube (b : ℕ) :
    ∑ u : Fin b, ∑ v : Fin b, (u.val + (b - v.val)) = b ^ 3 := by
  calc
    _ = ∑ _ : Fin b, ∑ v : Fin b, (v.val + (b - v.val)) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    _ = _ := by
      have h (v : Fin b) : v.val + (b - v.val) = b := by omega
      simp [h, pow_succ, mul_assoc]

theorem card_choices (p : ℕ) :
    Nat.card (Choices p) = ∑ n : Fin (p / 2), (n.val + 1) ^ 3 := by
  simp only [Choices, Nat.card_sigma, Nat.card_fin, cube]

theorem sum_cubes (m : ℕ) :
    4 * (∑ n : Fin m, (n.val + 1) ^ 3) = (m * (m + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    ring

theorem twice_card_signedRegion (ho : p % 2 = 1) :
    2 * Nat.card {x // SignedRegion p x} = ((p ^ 2 - 1) ^ 2) / 32 := by
  rw [Nat.card_congr (toRegion ho), card_region, card_choices]
  let m := p / 2
  have he : p ^ 2 - 1 = 4 * (m * (m + 1)) := by
    rw [show p = 2 * m + 1 by omega]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [he, mul_pow, ← sum_cubes m]
  exact (show ∀ z : ℕ, 2 * z = 4 ^ 2 * (4 * z) / 32 by intro; omega) _

end LatticeCount

public theorem sum_coefficients (k : ℕ) :
    2 * (∑ᶠ t : labelsNew k, degreeCoefficient t) = fillingDegreeFormula k := by
  rw [LatticeCount.finsum_eq_card]
  exact LatticeCount.twice_card_signedRegion (HalfTurnLattice.p_odd k)

end Yamabe.TorusCap.Chambers

end OAI
