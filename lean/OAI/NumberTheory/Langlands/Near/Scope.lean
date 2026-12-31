module

public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
public import OAI.NumberTheory.Langlands.Near.Ice

/-!
# An annulus and its forward overlap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF B

structure Scope (p : ℕ) where
  a : ℝ
  b : ℝ
  lower : (p : ℝ)⁻¹ < a
  upper : b < 1
  ab : a < b

variable {p : ℕ} [Fact p.Prime]
instance : Nonempty (Scope p) := by
  obtain ⟨a, ha, h⟩ := exists_between (inv_lt_one_of_one_lt₀ (one_lt_p p))
  obtain ⟨b, hb, h'⟩ := exists_between h
  exact ⟨⟨a, b, ha, h', hb⟩⟩

namespace Scope
variable (D : Scope p)

lemma pos : 0 < D.a := (inv_pos.mpr (p_pos p)).trans D.lower

lemma gap : 1 < D.a*p := by
  rw [← div_lt_iff₀ (p_pos p), one_div]
  exact D.lower

lemma top : 1 < D.b*p := D.gap.trans (mul_lt_mul_of_pos_right D.ab (p_pos p))

omit [Fact p.Prime] in
lemma one : D.a < 1 := D.ab.trans D.upper

abbrev I : Region := .Icc D.a (D.b*p) D.pos (D.one.trans D.top).le
abbrev J : Region := .Icc D.a D.b D.pos D.ab.le

lemma node : (1 : ℝ) ∈ D.I := ⟨D.one.le, D.top.le⟩

lemma sub : D.J ≤ D.I :=
  ⟨fun _ h => ⟨h.1, h.2.trans (D.upper.trans D.top).le⟩, id⟩

lemma fit : Region.Fits ((p : ℝ) ^ (1 : ℤ)) D.I D.J := by
  rw [zpow_one]
  exact ⟨fun _ h =>
    ⟨(D.one.trans D.gap).le.trans (by gcongr; exact h.1), by gcongr; exact h.2⟩, id⟩

lemma only : ∀ i : ℤ, (p : ℝ) ^ i ∈ D.I → i = 0 :=
  only_zero_node p (fun _ h =>
    ⟨D.lower.trans_le h.1, h.2.trans_lt (by simpa using mul_lt_mul_of_pos_right D.upper (p_pos p))⟩)

variable [Theory]

abbrev view := res p (Fl p) D.sub
abbrev turn := phi p (Fl p) 1 D.fit

variable (p) in
abbrev peer (K : Region) := res p (Fl p) K.le_allPlus

abbrev spot [Theta] := (theta p (Cp p)).comp (res p _ (Region.unit_le D.node))
variable (p) in
abbrev ray (K : Region) : Glass p K := t p (Cp p) K

lemma turn_peer (x) : D.turn (peer p _ x) = peer p _ (frob p _ x) :=
  (phi_res _).trans (res_phi _).symm

lemma view_peer (x) : D.view (peer p _ x) = peer p _ x := res_res _

lemma turn_ice (x : Snow p) : D.turn (ice _ x) = ice _ (x^p) := by
  refine (phi_teich _ (fun _ => x.property)).trans ?_
  rw [zpow_one]; rfl

lemma view_ice (x : Snow p) : D.view (ice _ x) = ice _ x :=
  res_teich _ (fun _ => x.property)

lemma gauss_turn {s : ℝ} (hs : s ∈ D.J) (x) :
    gauss s (D.turn x) = gauss (s*p) x :=
  (gauss_phi hs _).trans (by rw [zpow_one])

variable [Theta]

lemma spot_ice (x : Snow p) : D.spot (ice _ x) = x.val.sharp := by
  unfold spot; rw [AlgHom.comp_apply]
  change theta _ _ (res _ _ _ (teich _ _ _)) = _
  rw [res_teich _ (fun _ => x.property), theta_teich]

variable [TLaws]

lemma turn_ray : D.turn (ray p _) = p * ray p D.J :=
  (phi_t ..).trans (by rw [zpow_one, Algebra.smul_def, map_natCast])
lemma view_ray : D.view (ray p _) = ray p _ := res_t _
lemma peer_ray (K : Region) : peer p K (ray p _) = ray p _ := res_t _

variable [Divisors]

omit [TLaws] in
lemma ray_high (x) (n : ℕ) :
    ray p D.I ^ n ∣ x ↔ ray p .unit ^ n ∣ res p _ (Region.unit_le D.node) x :=
  t_pow_dvd_one D.node Region.full_Icc D.only _ _

lemma ray_dvd (x) : ray p D.I ∣ x ↔ D.spot x = 0 :=
  (by simpa using D.ray_high x 1 :
    ray p D.I ∣ x ↔ ray p .unit ∣ _).trans (theta_eq_zero_iff _).symm

end Scope
end OAI.NumberTheory.Langlands.Near
