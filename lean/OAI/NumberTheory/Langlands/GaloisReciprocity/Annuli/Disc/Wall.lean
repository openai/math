module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Center
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Stay
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Restriction to the local disc; uniform wall estimates
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc

open Spindle

variable (p : ℕ) [Fact p.Prime] [Theory]

variable (d : Deck)

def wall : Bath p d := xiP p (Cp p) _

variable {d}

omit [Theory] [Fact p.Prime] in
lemma middle (h : (1:ℝ) ∈ d) : (1:ℝ) ∈ d.region := by simpa using d.reg h

def focus (h : (1:ℝ) ∈ d) : Bath p d →ₐ[ℚ_[p]] Hub p :=
  B.res p _ (Region.unit_le (middle h))

def lens (a : ℕ) (h : (1:ℝ) ∈ d) := (arrive p a).comp (focus p h)

def sight [Theta] (h : (1:ℝ) ∈ d) := (theta p (Cp p)).comp (focus p h)

variable (h : (1:ℝ) ∈ d) (a : ℕ)

lemma norm_focus (x) : ‖focus p h x‖ = B.gauss 1 x := by
  rw [B.norm_unit, focus, B.gauss_res (by simp)]

lemma lens_norm (x) : ‖lens p a h x‖ ≤ B.gauss 1 x :=
  (arrive_norm _ _ (focus p h x)).trans_eq (norm_focus ..)

lemma lens_bound (x) : ‖lens p a h x‖ ≤ ‖x‖ :=
  (lens_norm ..).trans (B.gauss_le_norm _ (middle h))

lemma focus_teich (x) : focus p h (B.teich p _ x) = B.teich p _ x :=
  B.res_teich x (fun k => (d.free k).elim)

lemma focus_wall : focus p h (wall p d) = bar p := by
  rw [wall, bar, xiP, xiP, map_sub, focus_teich, map_natCast]

lemma pour_wall [WittData] {e} (l : e ≤ d) : pour l (wall p d) = wall p e := by
  rw [wall, wall, xiP, xiP, map_sub, map_natCast, pour_eq, B.res_teich _ (fun k => (d.free k).elim)]

lemma lens_wall : lens p a h (wall p d) = arrive p a (bar p) := by simp [lens, focus_wall]

lemma wall_assoc : Associated (lens p a h (wall p d)) (pin p a) := by
  rw [lens_wall]
  exact assoc_pin p a

variable [Theta]

lemma tiny_lift (z : Cp p) (hz : ‖z‖ ≤ 1) :
    ∃ x, sight p h x = z ∧ ‖x‖ ≤ 1 := by
  obtain ⟨x, rfl⟩ := Tilt.surjective_sharp (p:=p) z
  rw [Tilt.norm_sharp] at hz
  refine ⟨B.teich p _ x, by simp [sight, focus_teich], ?_⟩
  rw [B.norm_le_iff]
  intro s hs
  rw [B.gauss_teich hs _ (fun _ => hz)]
  exact Real.rpow_le_one (norm_nonneg _) hz (d.region.pos hs).le

lemma sight_lift (z : Cp p) :
    ∃ x, sight p h x = z ∧ ‖x‖ ≤ p*‖z‖ := by
  rcases eq_or_ne z 0 with rfl | ne
  · exact ⟨0, by simp⟩
  obtain ⟨n, g, k⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr ne) (one_lt_p p)
  let u := pp p (-(n + 1))

  have un : u ≠ 0 := pp_ne _ _
  have e : ‖u‖ = (p:ℝ) ^ (n + 1) := by rw [pp_norm, prad_int, neg_neg]
  have z0 : ‖u⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr un), mul_one, e]
    exact k
  obtain ⟨x, hx, nx⟩ := tiny_lift p h _ z0
  refine ⟨u • x, by rw [map_smul, hx, smul_inv_smul₀ un], ?_⟩
  have pp0 := zero_lt_one.trans (one_lt_p p)
  rw [norm_smul, e, zpow_add₀ pp0.ne', zpow_one, mul_comm _ (p:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (by positivity) nx).trans g.le) pp0.le

variable [Divisors]

lemma lens_sight (x) : ev p a (lens p a h x) = sight p h x :=
  ev_arrive _ _ _

lemma wall_dvd (x) : wall p d ∣ x ↔ sight p h x = 0 :=
  xiP_dvd_iff (middle h) x

variable (d)

lemma wall_norm : ‖wall p d‖ ≤ 1 := by
  rw [B.norm_le_iff]
  intro s hs
  rw [wall, gauss_xiP hs]
  have u := inv_le_one_of_one_le₀ (one_lt_p p).le
  exact max_le (Real.rpow_le_one (by positivity) u (d.region.pos hs).le) u

lemma wall_mul (x) : ‖x‖ ≤ p*‖wall p d * x‖ := by
  rw [B.norm_le_iff]
  intro s hs
  rw [←inv_mul_le_iff₀ (zero_lt_one.trans (one_lt_p p))]
  refine le_trans ?_ (B.gauss_le_norm _ hs)
  rw [B.gauss_mul, wall, gauss_xiP hs]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (B.gauss_nonneg ..)

lemma wall_inverse (no : (1:ℝ) ∉ d) (k : ℕ) :
    ∃ u, u * wall p d ^ k = 1 ∧ ‖u‖ ≤ pRad p (-k) := by
  have h : IsUnit (wall p d) :=
    isUnit_xiP (Region.full d.free) (fun h => no (by simpa using d.inv h))
  obtain ⟨u, e⟩ := h.exists_right_inv
  have n : ‖u‖ ≤ p := by simpa [e] using wall_mul p d u
  refine ⟨u ^ k, by rw [mul_comm, ←mul_pow, e, one_pow], ?_⟩
  rw [pRad, neg_neg, Real.rpow_natCast]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) n k)

variable {d}

/-- Cost per division. -/
def factor := pRad p (-(a + 2))

lemma scale_back (y) :
    ‖y‖ = pRad p (-(a + 1)) * ‖lens p a h (wall p d) * y‖ := by
  rw [lens_wall, arrive_bar, smul_mul_assoc, norm_smul, pin_mul, pp_norm,
    ←mul_assoc, ←pRad_add]
  push_cast
  rw [neg_add_cancel, pRad_zero, one_mul]

lemma wall_link : Link (lens p a h).toRingHom (wall p d) (factor p a) := by
  have pp := one_lt_p p
  have pm : pRad p (-1) = p := by simp [pRad]
  have big : (p:ℝ) ≤ factor p a := by
    rw [←pm, factor, pRad_le_pRad]; linarith
  refine ⟨wall_norm .., lens_bound p h a, pp.le.trans big, ?_, ?_⟩
  · intro b
    obtain ⟨x, e, n⟩ := sight_lift p h (ev p a b)
    have nx := n.trans (mul_le_mul_of_nonneg_left (eval_norm ..) (Nat.cast_nonneg _))
    have r : pin p a ∣ b - lens p a h x := by
      rw [pin_dvd, map_sub, lens_sight, e, sub_self]
    obtain ⟨y, g⟩ := (wall_assoc ..).dvd.trans r
    have ny : ‖y‖ ≤ factor p a * ‖b‖ := by
      rw [scale_back p h a, ←g, sub_eq_add_neg]
      have t : factor p a = pRad p (-(a + 1)) * p := by
        rw [←pm, ←pRad_add, factor]
        congr 1; ring
      rw [t, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (le_mul_of_one_le_left (norm_nonneg _) pp.le) ?_)) (pRad_nonneg ..)
      rw [norm_neg]; exact (lens_bound ..).trans nx
    exact ⟨(x, y), max_le (nx.trans (mul_le_mul_of_nonneg_right big (norm_nonneg _))) ny,
      (sub_eq_iff_eq_add'.mp g).symm⟩
  · rintro ⟨x, y⟩ e
    change lens p a h x + lens p a h (wall p d) * y = 0 at e
    have r := congrArg (ev p a) e
    rw [map_add, lens_sight, map_mul, lens_sight, (wall_dvd ..).mp (dvd_refl _),
      zero_mul, add_zero, map_zero] at r
    obtain ⟨z, rfl⟩ := (wall_dvd ..).mpr r
    refine ⟨z, (wall_mul ..).trans (mul_le_mul big (le_max_left ..) (norm_nonneg _)
      (pRad_nonneg ..)), Prod.ext rfl ?_⟩
    rw [map_mul, ←mul_add] at e
    have m := scale_back p h a (lens p a h z + y)
    rw [e, norm_zero, mul_zero, norm_eq_zero] at m
    exact neg_eq_of_add_eq_zero_right m

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc
