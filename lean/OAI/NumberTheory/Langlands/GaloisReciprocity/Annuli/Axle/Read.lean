module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Log
import OAI.ArithmeticGeometry.Langlands.FF.ThetaLog
public import OAI.ArithmeticGeometry.Langlands.PlusSt.RawFrame

/-!
# Reading period polynomials at turns and nodes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Polynomial PlusSt PlusSt
open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime] [Theory]
variable (d : Deck)

variable (p) in
def spill : Plus p →ₐ[ℚ_[p]] Bath p d := B.res p _ (Region.le_allPlus _)

def glance (j : Stroke p) : Poly p →ₐ[ℚ_[p]] Bath p d :=
  aevalTower ((brush j).comp (spill p d)) (drift d j)

variable {d} {e : Deck}

@[simp] lemma glance_C (j : Stroke p) (z) : glance d j (C z) = brush j (spill p d z) := by
  rw [glance, aevalTower_C]; rfl

@[simp] lemma glance_X (j : Stroke p) : glance d j X = drift d j :=
  aevalTower_X _ _

variable (p) in
def dawn (a : ℕ) : Plus p →ₐ[ℚ_[p]] Pad p a :=
  (arrive p a).comp (B.res p _ (Region.le_allPlus _))

variable (p) in
def view (a : ℕ) : Poly p →ₐ[ℚ_[p]] Pad p a :=
  aevalTower (dawn p a) (pole p a)

variable (p) in
def axleT : Poly p := C (t p (Cp p) _)

variable (p d) in
def spoke : Bath p d := t p (Cp p) _

lemma glance_T (j : Stroke p) : glance d j (axleT p) = brush j (spoke p d) := by
  rw [axleT, glance_C, spill, res_t']
  rfl

lemma view_C (a : ℕ) (z) : view p a (C z) = dawn p a z :=
  aevalTower_C _ _ _

lemma view_X (a : ℕ) : view p a X = pole p a :=
  aevalTower_X _ _

lemma view_T (a : ℕ) : view p a (axleT p) = arrive p a (t p (Cp p) _) := by
  rw [axleT, view_C, dawn, AlgHom.comp_apply, res_t']

lemma pour_spoke [WittData](l : e ≤ d) : pour l (spoke p d) = spoke p e := res_t' _

lemma pour_glance [WittData] {j : Stroke p} (h : Fleck j) (l : e ≤ d) (z) :
    pour l (glance d j z) = glance e j z := by
  induction z using Polynomial.induction_on' with
  | add _ _ t u => simp only [map_add, t, u]
  | monomial =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, glance_C, glance_X, pour_drift h,
      ← brush_pour]
    rw [spill, pour_eq, B.res_res]; rfl

lemma phi_glance {j : Stroke p} (h : Fleck j)
    (l : Region.Fits ((p : ℝ) ^ (1 : ℤ)) d.region e.region) (z) :
    B.phi p _ 1 l (glance d j z) = glance e j (PlusSt.phi p z) := by
  induction z using Polynomial.induction_on' with
  | add _ _ t u => simp only [map_add, t, u]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, glance_C, glance_X, phi_drift h,
      PlusSt.phi, aevalTower_C, aevalTower_X, map_natCast, AlgHom.comp_apply]
    congr 1
    change _ = glance e j (C (B.frob p _ a))
    rw [glance_C]
    unfold brush spill
    rw [← B.map_phi, B.phi_res, B.frob_apply, B.res_phi]

lemma galois_glance (g : Gp p) (z) :
    glance d (gstroke g) z = glance d 1 (PlusSt.galois p g z) := by
  induction z using Polynomial.induction_on' with
  | add _ _ t u => simp only [map_add, t, u]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, glance_C, glance_X, drift_gstroke,
      PlusSt.galois, aevalTower_C, aevalTower_X, map_add, AlgHom.comp_apply, drift_one, zero_add,
      brush_one, shift, map_smul]
    rw [spill, res_t']
    congr 1
    change _ = glance d 1 (C (g • a))
    rw [glance_C, brush_one, spill, B.res_smul]; rfl

lemma scent_glance [WittData]{U : Set (Stroke p)} (h : Scent U (drift d)) (z) :
    Scent U (fun j => glance d j z) := by
  induction z using Polynomial.induction_on' with
  | add _ _ t u =>
    simp only [map_add]
    exact t.add u
  | monomial =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, glance_C, glance_X]
    exact (scent_brush _).mul (h.pow _)

lemma glance_tendsto [WittData] (z : Poly p) :
    Tendsto (fun j => glance d j z) (germ p) (𝓝 (glance d 1 z)) := by
  obtain ⟨U, hu, s⟩ := fragrant (p := p) (d := d)
  exact (scent_glance s z).tendsto hu

lemma lens_spill (a : ℕ) (h : (1 : ℝ) ∈ d) (z) :
    lens p a h (spill p d z) = dawn p a z := by simp [lens, focus, spill, dawn]

variable [Theta] [Divisors]

lemma spoke_unit (h : Calm p d) : IsUnit (spoke p d) := by
  apply Divisors.isUnit_t (Region.full d.free)
  intro i hi
  rw [only_zero_node p (fun _ => inside_reg h.1) i hi, zpow_zero] at hi
  exact h.2 (by simpa using d.inv hi)

lemma spoke_wall (h : Inside p d) : Associated (spoke p d) (wall p d) :=
  (Divisors.associated_xiP_t (Region.full d.free)
    (only_zero_node p (fun _ => inside_reg h))).symm

def axleKey (h : Calm p d) := ((spoke_unit h).unit⁻¹ : (Bath p d)ˣ).val

lemma key_spoke (h : Calm p d) : axleKey h * spoke p d = 1 := (spoke_unit h).unit.inv_val

variable (p) in
lemma key_bound [TLaws][WittData] :
    ∃ C : ℝ, 0 < C ∧ ∀ d (h : Calm p d), ‖axleKey h‖ ≤ C := by
  let D := grand p
  obtain ⟨x, _, m⟩ := (show IsCompact D.region.carrier from isCompact_Icc).exists_isMinOn
    D.region.nonempty (B.continuousOn_gauss (spoke p D))

  have pos : 0 < B.gauss x (spoke p D) := B.gauss_pos _ t_ne_zero
  refine ⟨1 / _, one_div_pos.mpr pos, fun d h => (bath_norm _ _).mpr fun s hs =>
    (le_div_iff₀ pos).mpr ?_⟩
  let l : d ≤ D := to_grand h.1
  have e : B.gauss x (spoke p D) ≤ B.gauss s⁻¹ (spoke p d) := by
    rw [← pour_spoke l, pour_eq, B.gauss_res (d.reg hs)]
    exact m (D.reg (l hs))
  refine (mul_le_mul_of_nonneg_left e (B.gauss_nonneg ..)).trans ?_
  rw [← B.gauss_mul, key_spoke, B.gauss_one]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
