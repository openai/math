module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.PoleFiltration

/-!
# Obtaining the short cubic equation

Starting with functions x, y with a double and triple pole at O (and no others),
cancel leading poles in y²−x³ by successive changes of coordinates, using that
the only functions with poles at most O are the constants. We also check smoothness,
since in the singular case we'd get a function with a single simple pole.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

variable {O : Place F} {x y : F}

section
variable [PlaceTheory] [IsCurve F]

private theorem reduce6 (hx : Leading O 2 x) (hy : Leading O 3 y) :
    ∃ x', Leading O 2 x' ∧ Below O 5 (y^2 - x'^3) := by
  obtain ⟨c, hc, h⟩ := Leading.cancel (n := 5) (hy.pow 2) (hx.pow 3)
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 3 by decide)
  refine ⟨C t * x, hx.cmul (fun e => hc (by rw [e]; norm_num)), ?_⟩
  rwa [mul_pow, ← map_pow]

private theorem reduce5 (hx : Leading O 2 x) (hy : Leading O 3 y)
    (h : Below O 5 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 4 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.mul hy)
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - C t * x, hy.sub (hx.toBelow.cmul t) (by decide), ?_⟩
  rw [show (y - C t * x)^2 - x^3 =
    (y^2 - x^3 - C (2*t) * (x*y)) + C (t^2) * x^2 by simp [map_ofNat]; ring]
  exact hc.add ((hx.pow 2).toBelow.cmul _)

private theorem reduce4 (hx : Leading O 2 x) (h : Below O 4 (y^2 - x^3)) :
    ∃ x', Leading O 2 x' ∧ Below O 3 (y^2 - x'^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.pow 2)
  obtain ⟨t, rfl⟩ : ∃ t, c = -3*t := ⟨-(c/3), by field_simp⟩
  refine ⟨x - C t, hx.shift t (by decide), ?_⟩
  rw [show y^2 - (x - C t)^3 =
    (y^2 - x^3 - C (-3*t) * x^2) - C (3*t^2)*x + C (t^3) by simp [map_ofNat]; ring]
  exact (hc.sub ((hx.toBelow.cmul _).mono (by decide))).add (.const _)

private theorem reduce3 (hy : Leading O 3 y) (h : Below O 3 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 2 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel hy
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - C t, hy.shift t (by decide), ?_⟩
  rw [show (y - C t)^2 - x^3 =
    (y^2 - x^3 - C (2*t) * y) + C (t^2) by simp [map_ofNat]; ring]
  exact hc.add (.const _)

end

private theorem of_singular {a b : K} (h : 4*a^3 + 27*b^2 = 0) :
    ∃ r, a = -3*r^2 ∧ b = 2*r^3 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a/3) (show 0 < 2 by decide)
  obtain rfl : a = -3*r^2 := by rw [hr]; field_simp
  have e : b^2 = (2*r^3)^2 := by linear_combination h/27
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp e) with eq | eq
  · exact ⟨r, rfl, eq⟩
  · exact ⟨-r, by ring, by rw [eq]; ring⟩

private theorem simple_of_sq {t : F} (h : Leading O 2 (t^2)) : Leading O 1 t := by
  refine .of_pos ?_ ?_ (by decide)
  · have := h.ord
    rw [O.ord_pow] at this
    norm_num at this
    omega
  · intro P ne
    have := h.reg ne
    rw [Place.Reg, P.ord_pow] at this
    norm_num at this
    unfold Place.Reg
    omega

private theorem smooth (hx : Leading O 2 x) {a b : K}
    (e : y^2 = x^3 + C a * x + C b)
    (h1 : ∀ t, Below O 1 t → ∃ c, t = C c) :
    4*a^3 + 27*b^2 ≠ 0 := by
  intro h
  obtain ⟨r, rfl, rfl⟩ := of_singular h
  let t := y / (x - C r)
  have eq : t^2 = x - C (-2*r) := by
    rw [show t = _/_ by rfl, div_pow, e]
    apply (div_eq_iff (pow_ne_zero _ (hx.shift r (by decide)).ne)).mpr
    simp [map_ofNat]
    ring
  have ht : Leading O 1 t := simple_of_sq (by rw [eq]; exact hx.shift _ (by decide))
  obtain ⟨c, hc⟩ := h1 t ht.toBelow
  exact ht.nonconstant (by decide) ⟨c, hc.symm⟩

/-- Construct short Weierstrass coordinates by leading-term cancellation. -/
public theorem exists_equation [PlaceTheory] [IsCurve F]
    (h1 : ∀ t, Below O 1 t → ∃ c, t = C c)
    (h2 : ∃ x, Leading O 2 x) (h3 : ∃ y, Leading O 3 y) :
    ∃ x y a b, Leading O 2 x ∧ Leading O 3 y ∧
      y^2 = x^3 + C a * x + C b ∧ 4*a^3 + 27*b^2 ≠ 0 := by
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy⟩ := h3
  obtain ⟨x, hx, h⟩ := reduce6 hx hy
  obtain ⟨y, hy, h⟩ := reduce5 hx hy h
  obtain ⟨x, hx, h⟩ := reduce4 hx h
  obtain ⟨y, hy, h⟩ := reduce3 hy h
  obtain ⟨a, ha⟩ := h.cancel hx
  obtain ⟨b, hb⟩ := h1 _ ha
  have e : y^2 = x^3 + C a * x + C b := by rw [← hb]; ring
  exact ⟨x, y, a, b, hx, hy, e, smooth hx e h1⟩

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
