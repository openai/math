module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Basic
public import Mathlib.FieldTheory.Separable

/-!
# The two lines

* Parameter line, coordinate u; ring `B`. Horizontal arithmetic.
* Detector line, coordinate z; ring `R`.

For context
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector

open Polynomial Filter
open scoped Topology

/-- Algebraic integers. -/
abbrev O := ↥(integralClosure ℤ qbar)

/-- Nonempty open on the u-line. -/
structure Base where
  D : qbar[X]
  ne : D ≠ 0

namespace Base

/-- Functions on the base. -/
abbrev B (A : Base) := Localization.Away A.D

/-- Geometric points; includes conjugations. -/
abbrev Pt (A : Base) := A.B →+* ℂ

variable {A : Base}

abbrev u (A : Base) : A.B := algebraMap qbar[X] _ X

abbrev Pt.emb (b : A.Pt) : qbar →+* ℂ := b.comp (algebraMap qbar A.B)
abbrev Pt.coord (b : A.Pt) : ℂ := b A.u

abbrev ordinary (A : Base) (σ : qbar →+* ℂ) (u : ℂ) : Prop :=
  eval₂ σ u A.D ≠ 0

/-- Lift ordinary u-value to a point of base. -/
def pt (A : Base) (σ : qbar →+* ℂ) (u : ℂ) (h : A.ordinary σ u) : A.Pt :=
  IsLocalization.Away.lift A.D (g := eval₂RingHom σ u) (isUnit_iff_ne_zero.mpr h)

@[simp]
lemma pt_emb (σ : qbar →+* ℂ) (u : ℂ) (h : A.ordinary σ u) :
    (A.pt σ u h).emb = σ := by
  ext x
  unfold Pt.emb pt
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply qbar qbar[X] A.B,
    IsLocalization.Away.lift_eq]
  exact eval₂_C ..

@[simp]
lemma pt_coord (σ : qbar →+* ℂ) (u : ℂ) (h : A.ordinary σ u) :
    (A.pt σ u h).coord = u := by
  unfold Pt.coord Base.u pt
  rw [IsLocalization.Away.lift_eq]
  exact eval₂_X ..

lemma Pt.comp_poly (b : A.Pt) :
    (b : A.B →+* ℂ).comp (algebraMap qbar[X] A.B) = eval₂RingHom b.emb b.coord := by
  apply Polynomial.ringHom_ext
  · intro x; rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, Pt.emb, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply qbar qbar[X] A.B]; rfl
  · rw [coe_eval₂RingHom, eval₂_X]; rfl

lemma Pt.on_poly (b : A.Pt) (p : qbar[X]) :
    b (algebraMap qbar[X] A.B p) = eval₂ b.emb b.coord p :=
  DFunLike.congr_fun b.comp_poly p

lemma Pt.ordinary (b : A.Pt) : A.ordinary b.emb b.coord := by
  rw [Base.ordinary, ← b.on_poly]
  exact ((IsLocalization.Away.algebraMap_isUnit A.D).map b).ne_zero

lemma Pt.ext {b c : A.Pt} (h : b.emb = c.emb) (e : b.coord = c.coord) : b = c := by
  apply IsLocalization.ringHom_ext (Submonoid.powers A.D)
  rw [Pt.comp_poly, Pt.comp_poly, h, e]

abbrev Valid (A : Base) : Prop := A.D.eval 1 ≠ 0

lemma Valid.ordinary (h : A.Valid) (σ : qbar →+* ℂ) : A.ordinary σ 1 := by
  unfold Base.ordinary
  rw [← map_one σ, eval₂_at_apply]
  exact (_root_.map_ne_zero σ).mpr h

lemma open_ordinary (A : Base) (σ : qbar →+* ℂ) : IsOpen {x | A.ordinary σ x} := by
  simp only [ordinary, ← eval_map]
  exact isOpen_ne_fun (A.D.map σ).continuous continuous_const

lemma B_inj (A : Base) : Function.Injective (algebraMap qbar[X] A.B) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors A.ne)

instance (A : Base) : IsDomain A.B :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors A.ne)

end Base

structure Line (A : Base) where
  Δ : A.B[X]
  sep : Δ.Separable
  lc : IsUnit Δ.leadingCoeff
  dvd : X ∣ Δ

namespace Line

variable {A : Base}

abbrev R (L : Line A) := Localization.Away L.Δ
abbrev i (L : Line A) : A.B[X] →+* L.R := algebraMap _ _

/-- Complex ordinary locus above b. -/
abbrev U (L : Line A) (b : A.Pt) : Set ℂ := {z | eval₂ b z L.Δ ≠ 0}

def eval (L : Line A) (b : A.Pt) (z : L.U b) : L.R →+* ℂ :=
  IsLocalization.Away.lift L.Δ (g := eval₂RingHom b z)
    (isUnit_iff_ne_zero.mpr z.property)

lemma ne (L : Line A) : L.Δ ≠ 0 := L.sep.ne_zero

lemma i_inj (L : Line A) : Function.Injective L.i :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

instance (L : Line A) : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

lemma eval_poly (L : Line A) (b : A.Pt) (z : L.U b) (p : A.B[X]) :
    L.eval b z (L.i p) = eval₂ b (z : ℂ) p :=
  IsLocalization.Away.lift_eq L.Δ _ _

lemma open_U (L : Line A) (b : A.Pt) : IsOpen (L.U b) := by
  simp only [U, ← eval_map]
  exact isOpen_ne_fun (L.Δ.map b).continuous continuous_const

lemma zero_notMem_U (L : Line A) (b : A.Pt) : (0 : ℂ) ∉ L.U b := by
  intro h
  apply h
  obtain ⟨q,hq⟩ := L.dvd
  rw [hq, eval₂_mul, eval₂_X, zero_mul]

/-- Disk radius safe for cusp expansions. -/
abbrev Clear (L : Line A) (b : A.Pt) (r : ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → z ∈ L.U b

lemma Clear.mono {L : Line A} {b : A.Pt} {r s : ℝ} (h : L.Clear b r) (hs : s ≤ r) :
    L.Clear b s := fun z hn hl => h z hn (lt_of_lt_of_le hl hs)

structure Anchor (L : Line A) where
  b : A.Pt
  a : ℚ
  pos : 0 < a
  clear : L.Clear b (4 * (a : ℝ))

namespace Anchor
variable {L : Line A} (o : L.Anchor)

lemma apos : (0:ℝ) < o.a := by exact_mod_cast o.pos

abbrev z : L.U o.b := ⟨(o.a : ℂ), o.clear _ (by exact_mod_cast o.pos.ne') (by
  simp [abs_of_pos o.apos]; linarith [o.apos])⟩

end Anchor

lemma constant_unit (L : Line A) {q : A.B[X]} (hq : L.Δ = X * q) :
    IsUnit (q.coeff 0) := by
  have h : IsCoprime (L.Δ.coeff 0) ((derivative L.Δ).coeff 0) :=
    IsCoprime.map L.sep (constantCoeff (R := A.B))
  simpa [hq, isCoprime_zero_left, derivative_mul] using h

lemma normalize (L : Line A) :
    ∃ q : A.B[X], ∃ c : A.Bˣ, q.coeff 0 = 1 ∧ L.Δ = C c.val * X * q := by
  obtain ⟨q,hq⟩ := L.dvd
  obtain ⟨c,hc⟩ := L.constant_unit hq
  refine ⟨C c⁻¹.val * q, c, ?_, ?_⟩
  · rw [coeff_C_mul, ← hc, Units.inv_mul]
  · rw [hq, mul_assoc, ← mul_assoc X, ← mul_assoc, mul_comm X (C c⁻¹.val),
      ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

lemma uniform_clear (L : Line A) (S : Set A.Pt)
    (h : ∀ x, ∃ M : ℝ, ∀ b ∈ S, ‖b x‖ ≤ M) :
    ∃ r > 0, ∀ b ∈ S, L.Clear b r := by
  choose M hM using h
  obtain ⟨q,c,h0,hq⟩ := L.normalize
  obtain ⟨p,hp⟩ : X ∣ q - 1 := X_dvd_iff.mpr (by simp [h0])
  let K := ∑ i ∈ Finset.range (p.natDegree+1), |M (p.coeff i)|
  have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 / (K+1), by positivity, fun b hb z hz hz' => ?_⟩
  rw [lt_div_iff₀ (by positivity : 0 < K+1)] at hz'
  have hz1 : ‖z‖ ≤ 1 := by linarith [mul_nonneg (norm_nonneg z) K0]
  have bnd : ‖eval₂ b z p‖ ≤ K := by
    rw [eval₂_eq_sum_range]
    refine le_trans (norm_sum_le ..) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) ?_
    · exact pow_le_one₀ (norm_nonneg _) hz1
    · exact le_trans (hM _ b hb) (le_abs_self _)
  change eval₂ b z L.Δ ≠ 0
  rw [hq, eval₂_mul, eval₂_mul, eval₂_C, eval₂_X]
  refine mul_ne_zero (mul_ne_zero (c.isUnit.map b).ne_zero hz) (fun e => ?_)
  have hzp := congr_arg (eval₂ b z) hp
  rw [eval₂_sub, e, eval₂_one, zero_sub, eval₂_mul, eval₂_X] at hzp
  have he := congr_arg (‖·‖) hzp
  rw [norm_neg, norm_one, norm_mul] at he
  exact (lt_self_iff_false 1).mp <|
    lt_of_le_of_lt (he.le.trans <| mul_le_mul_of_nonneg_left
      (bnd.trans (by linarith)) (norm_nonneg _)) hz'

end Line

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
