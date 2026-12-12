module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Still
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Pure
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding

/-!
# Two views of polarization

`Glow` via View.Still (Weil positivity; Hodge morphism).
`Polar` via Spec.V flags (antipodal; includes a range bound).

Builds on OAI.NumberTheory.Transcendence.MumfordTate.Spec.View, Groups.RSys and Groups.Hodge, the polarization arguments for period relations,
IteratedPeriods.PeriodDiskLimits. Especially adapts OAI.NumberTheory.Transcendence.MumfordTate.Spec.Still
(e.g., positivity on pieces) and Spec.V.Flag
(weight zero there). For cusp realization, *Arithmetic estimates*.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem

open Matrix Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec View
open Complex (I)
open scoped ComplexOrder Kronecker

variable {n : Type} [DecidableEq n] [Fintype n] {w : ℤ}
variable {B : Mat n} {P : Pairing n}

section Still

variable {X : RSys ⊤ HT n}

lemma orth (q : P.Q = I ^ (-w) • B) (r : IsRationalPoint ℚ B) (x y : n → ℂ) :
    P.h x y = 0 ↔ x ⬝ᵥ B *ᵥ star y = 0 := by
  have e := twist_matrix_mulVec Complex.conjAe.toRingEquiv B y
  rw [r _ (Fixes.rat _)] at e
  change star (B *ᵥ y) = B *ᵥ star y at e
  change star x ⬝ᵥ P.Q *ᵥ y = _ ↔ _
  rw [q, smul_mulVec, dotProduct_smul, smul_eq_zero,
    or_iff_right (zpow_ne_zero _ Complex.I_ne_zero),
    ← star_eq_zero, star_dotProduct, star_star, dotProduct_comm _ x, e]

lemma eigen {p : ℤ} {v} (h : v ∈ X.hodgePiece id (p, w - p)) :
    (X.T weilParam).val *ᵥ v = ((-1 : ℂ)^p * I ^ (-w)) • v := by
  rw [← id_eq weilParam, RSys.mem_hodgePiece.mp h, hodgeChar_apply]
  congr 1
  simp [weilParam]
  rw [← Complex.inv_I, _root_.inv_zpow, zpow_sub₀ Complex.I_ne_zero, inv_div,
    div_eq_mul_inv, ← mul_assoc, ← mul_zpow, Complex.I_mul_I]

lemma unphase (h : Still X w B) :
    (I ^ (-w) • B).IsHermitian := by
  have s := OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.symmetry h.mhs h.pure tate_line
    (by rw [← line_eq]; exact h.polar : X.IsPolarization weilParam _ B)
  rw [IsHermitian, conjTranspose_smul, h.polar.isHom.rat.conjTranspose_eq, s, smul_smul]
  congr 1
  simp
  rw [← _root_.inv_zpow, ← mul_zpow, ← _root_.inv_zpow]
  simp

lemma antipodal (h : Still X w B) (q : P.Q = I ^ (-w) • B)
    (lo : X.F id (-P.L) = ⊤) (hi : X.F id (P.L + 1) = ⊥) :
    IteratedPeriods.Antipodal P w (X.F id) := by
  have an (p) (v : n → ℂ) :
      star v ∈ X.F id (w - p + 1) ↔ ∀ x ∈ X.F id p, P.h x v = 0 := by
    simp_rw [orth q h.polar.isHom.rat]
    rw [h.mem_F_iff, show w + 1 - (w - p + 1) = p by omega]
  refine ⟨⟨X.anti_F _, lo, hi, ?_⟩, an⟩
  intro p v hv hn ho
  have g := (an (p+1) v).mpr ho
  rw [show w - (p+1) + 1 = w - p by omega] at g
  have e := (Complex.pos_iff.mp (h.polar.pos hn)).1
  rw [eigen (h.piece p ⟨hv, g⟩), mulVec_smul, dotProduct_smul, smul_eq_mul, mul_assoc] at e
  rw [Pairing.model_h, q, smul_mulVec, dotProduct_smul, ← Complex.re_ofReal_mul]
  push_cast
  exact e

variable (mx : X.IsMHS id)
include mx

lemma pure_iff :
    X.PureWeight id w ↔ ∀ i, X.W id i = if w ≤ i then ⊤ else ⊥ := by
  constructor
  · intro wx i
    split_ifs with h
    · exact top_unique ((wx.W_top mx.exhausts).ge.trans (X.mono_W _ h))
    · exact wx.W_eq_bot (lt_of_not_ge h)
  · intro hw
    exact RSys.pureWeight_of_W (by rw [hw, ite_eq_right (by omega)]) (by rw [hw, ite_eq_left le_rfl])

variable (wx : X.PureWeight id w)
include wx

lemma antipodal_weil (a : IteratedPeriods.Antipodal P w (X.F id)) :
    (X.T weilParam).val = I ^ (-w) • P.C (X.F id) := by
  refine Matrix.mulVec_injective (funext fun v => ?_)
  have h : v ∈ ⨆ i, X.hodgePiece id i := (show (⨆ i, X.hodgePiece id i) = ⊤ from
    mx.exhausts).ge Submodule.mem_top
  refine Submodule.iSup_induction (motive := fun x => (X.T weilParam).val *ᵥ x =
    (I ^ (-w) • P.C (X.F id)) *ᵥ x) _ h ?_ (by simp)
    (by intro _ _ hx hy; rw [mulVec_add, mulVec_add, hx, hy])
  · clear h v
    rintro ⟨p, q⟩ v hv
    by_cases hi : q = w - p
    · subst q
      have hc : star v ∈ X.hodgePiece id (w - p, p) := by
        change _ ∈ X.hodgePiece id (p, w - p).swap
        rw [← wx.conjSub_hodgePiece mx, mem_conjSub, star_star]
        exact hv
      have g := (a.1.proj_gr p).fix v
        ⟨X.hodgePiece_le_F id (p, w - p) hv, (a.2 (p + 1) v).mp (by
          rw [show w - (p+1) + 1 = w - p by omega]
          exact X.hodgePiece_le_F id (w - p, p) hc)⟩
      rw [eigen hv, smul_mulVec]
      conv_rhs => rw [← g, mulVec_mulVec, a.1.C_mul_gr, smul_mulVec, g, smul_smul, mul_comm]
    · rw [wx.hodgePiece_eq_bot (by simp; omega), Submodule.mem_bot] at hv
      simp [hv]

lemma still (a : IteratedPeriods.Antipodal P w (X.F id)) (q : P.Q = I ^ (-w) • B)
    (r : IsRationalPoint ℚ B) :
    Still X w B := by
  refine ⟨mx, wx, ?_, ?_⟩
  swap
  · rw [antipodal_weil mx wx a, mul_smul_comm, ← smul_mul_assoc, ← q]
    exact a.1.posDef
  rw [line_eq, ← RSys.tateTwist]
  have m := mx.dual.tateTwist tate_line (-w)
  refine (mx.hasMHS.isHom_iff m.hasMHS _).mpr ⟨r, ?_, ?_⟩
  · intro i
    rw [← mx.hasMHS.W_eq, ← m.hasMHS.W_eq, (pure_iff mx).mp wx,
      (pure_iff m).mp (wx.dual.tateTwist tate_line (-w)), show -w - 2 * -w = w by omega]
    split <;> simp
  · intro i
    rw [← mx.hasMHS.F_eq, ← m.hasMHS.F_eq,
      tate_line.tateTwist_F, mx.exhausts.dual_F]
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_dotPerp, mulVecLin_apply]
    have g := (a.2 (1 - (i + -w)) (star y)).mp (by
      rw [star_star, show w - (1 - (i + -w)) + 1 = i by omega]
      exact hy)
    simp_rw [orth q r, star_star] at g
    exact fun x hx => (dotProduct_comm _ x).trans (g x hx)

end Still

variable {p : ℕ} [Fact p.Prime] {H : Hall} {V : HodgeSystem p H n}

/-- Pure weight and polarization (matrix `B` over ℚ) via
positivity after multiplication by the Weil operator.
Conventions as in `Still`. Last clause: congruence under changes
of marking, i.e., flat polarization of the Betti local system.
No arithmeticity constraint on it.
-/
public structure Glow (V : HodgeSystem p H n) (w : ℤ) (B : Mat n) : Prop where
  fiber (x : H.Mark) : Still (V.fiber x).sys w B
  isom (x y e) :
    let g := (V.shift x y e).val.map (algebraMap ℚ ℂ)
    gᴴ * B * g = B

public lemma Glow.rat (h : V.Glow w B) : IsRationalPoint ℚ B :=
  (h.fiber H.zero).polar.isHom.rat

public lemma Glow.isUnit (h : V.Glow w B) : IsUnit B :=
  (h.fiber H.zero).polar.isUnit

public lemma Glow.symmetry (h : V.Glow w B) : Bᵀ = (-1 : ℂ)^w • B := by
  have f := h.fiber H.zero
  apply OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.symmetry f.mhs f.pure tate_line
  rw [← line_eq]
  exact f.polar

public lemma Glow.weight (h : V.Glow w B) (x : H.Mark) (i : ℤ) :
    (V.fiber x).W i = if w ≤ i then ⊤ else ⊥ := by
  rw [← (V.fiber x).sys_hasMHS.W_eq]
  exact (pure_iff (h.fiber x).mhs).mp (h.fiber x).pure i

/-- From polarized flags to pure polarized Hodge structures. -/
public lemma Polar.glow (h : V.Polar w P) :
    V.Glow w (I ^ w • P.Q) where
  fiber x := by
    have m := (V.fiber x).sys_hasMHS
    apply still (P := P) m.isMHS _ _ _ h.rational
    · rw [pure_iff m.isMHS, m.W_eq]
      exact h.weight x
    · rw [m.F_eq]
      exact h.anti x
    · rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ Complex.I_ne_zero), one_smul]
  isom x y e := by
    dsimp only
    rw [mul_smul_comm, smul_mul_assoc, h.isom x y e]

/-- Conversely: to polarized flags; needs uniform range of Hodge indices. -/
public lemma Glow.exists_polar (h : V.Glow w B) (L : ℕ)
    (lo : ∀ x, (V.fiber x).F (-L) = ⊤) (hi : ∀ x, (V.fiber x).F (L + 1) = ⊥) :
    ∃ P : Pairing n, P.L = L ∧ P.Q = I ^ (-w) • B ∧ V.Polar w P := by
  let P : Pairing n :=
    { Q := I ^ (-w) • B, L := L
      herm := unphase (h.fiber H.zero)
      isUnit := h.isUnit.smul (Units.mk0 _ (zpow_ne_zero _ Complex.I_ne_zero)) }
  have q : P.Q = I ^ (-w) • B := rfl
  refine ⟨P, rfl, q, h.weight, ?_, ?_, ?_⟩
  · rw [q, smul_smul, _root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ Complex.I_ne_zero), one_smul]
    exact h.rat
  · intro x y e
    rw [Pairing.Isom, q, mul_smul_comm, smul_mul_assoc, h.isom x y e]
  · intro x
    rw [← (V.fiber x).sys_hasMHS.F_eq]
    exact antipodal (h.fiber x) q
      (by rw [(V.fiber x).sys_hasMHS.F_eq]; exact lo x)
      (by rw [(V.fiber x).sys_hasMHS.F_eq]; exact hi x)

/-! ## Operations -/

variable {m : Type} [DecidableEq m] [Fintype m] {X : HodgeSystem p H m}
variable {D : Mat m} {k : ℤ}

public lemma Glow.pull (h : V.Glow w B) {J : Hall} (f : Pass J H) :
    (V.pull f).Glow w B where
  fiber x := h.fiber (f.lift x)
  isom _ _ e := h.isom _ _ (f.overlaps e)

private lemma val_map (a : GL n ℚ) :
    (GeneralLinearGroup.map (algebraMap ℚ ℂ) a).val =
      a.val.map (algebraMap ℚ ℂ) := rfl

public lemma Glow.tensor (h : V.Glow w B) (g : X.Glow k D) :
    (V.tensor X).Glow (w + k) (B ⊗ₖ D) where
  fiber x := by
    rw [tensor_fiber, MHS.tens_sys]
    exact (h.fiber x).tens (g.fiber x)
  isom x y e := by
    dsimp only
    rw [tensor_toArithmeticSystem, ArithmeticSystem.tensor_shift, ← val_map, map_glTens, glTens_val]
    dsimp only
    rw [val_map, val_map, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul, h.isom x y e, g.isom x y e]

public lemma Glow.dual (h : V.Glow w B) :
    V.dual.Glow (-w) (B⁻¹)ᵀ where
  fiber x := by
    rw [dual_fiber, MHS.dual_sys]
    exact (h.fiber x).dual
  isom x y e := by
    dsimp only
    rw [dual_toArithmeticSystem, ArithmeticSystem.dual_shift, ← val_map, map_glDual,
      glDual_val, coe_units_inv, val_map,
      show ∀ g : Mat n, gᵀᴴ = gᴴᵀ from fun _ => rfl,
      conjTranspose_nonsing_inv, ← transpose_mul, ← transpose_mul,
      ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, h.isom x y e]

-- These two lemmas adapt private scale and denom in MumfordTate.H.CICoordinates.
public lemma Glow.scale (h : V.Glow w B) {d : ℚ} (hd : 0 < d) :
    V.Glow w (d • B) where
  fiber x := by
    have f := h.fiber x
    refine ⟨f.mhs, f.pure, f.polar.isHom.smul d, ?_⟩
    rw [Matrix.smul_mul, ← IsScalarTower.algebraMap_smul ℝ]
    exact f.polar.posDef.smul (by simpa using hd)
  isom x y e := by
    dsimp only
    rw [mul_smul_comm, smul_mul_assoc, h.isom x y e]

public lemma Glow.clear (h : V.Glow w B) :
    ∃ d : ℚ, 0 < d ∧ ∃ b : Matrix n n ℤ, b.map (algebraMap ℤ ℂ) = d • B := by
  obtain ⟨a, rfl⟩ := isRationalPoint_matrix_iff_range.mp h.rat
  obtain ⟨e, he⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun x : n × n => a x.1 x.2)
  have ne : (e.val : ℚ) ≠ 0 := by
    exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp e.property
  choose c hc using fun i j => he (i, j)
  refine ⟨(e.val : ℚ) * e.val, mul_self_pos.mpr ne, of (fun i j => e.val * c i j), ?_⟩
  ext i j
  simpa [Rat.smul_def, mul_assoc] using
    congrArg (fun t : ℚ => (e.val : ℂ) * (t : ℂ)) (hc i j)

/-- In weight zero, can map Hodge vectors to Hodge covectors,
via a nonsingular integral matrix commuting with changes of mark. -/
public lemma Glow.dualize (h : V.Glow 0 B) :
    ∃ a : Matrix n n ℤ,
      Function.Surjective (a.map (Int.castRingHom ℚ)).mulVec ∧
      (∀ x, (V.fiber x).IsHom (V.dual.fiber x) (a.map (Int.castRingHom ℂ))) ∧
      ∀ x y e, (V.dual.shift x y e).val * a.map (Int.castRingHom ℚ) =
        a.map (Int.castRingHom ℚ) * (V.shift x y e).val := by
  obtain ⟨d, hd, a, r⟩ := h.clear
  have g := h.scale hd
  change a.map (Int.castRingHom ℂ) = _ at r
  rw [← r] at g
  have cast : (a.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      a.map (Int.castRingHom ℂ) := by simp
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [← surjective_mulVec_map_iff _ (algebraMap ℚ ℂ), cast, mulVec_surjective_iff_isUnit]
    exact g.isUnit
  · intro x
    rw [dual_fiber, ← MHS.sys_isHom, MHS.dual_sys]
    simpa only [line_zero, RSys.lineTwist_unit] using (g.fiber x).polar.isHom
  · intro x y e
    let s := V.shift x y e
    let b := a.map (Int.castRingHom ℚ)
    have t : s.valᵀ * b * s.val = b := by
      apply Matrix.map_injective (algebraMap ℚ ℂ).injective
      have r' : s.valᵀ.map (algebraMap ℚ ℂ) = (s.val.map (algebraMap ℚ ℂ))ᴴ := by
        ext; simp
      dsimp only [b]
      rw [Matrix.map_mul, Matrix.map_mul, cast, r']
      exact g.isom x y e
    rw [dual_toArithmeticSystem, ArithmeticSystem.dual_shift, glDual_val]
    change (s⁻¹).valᵀ * b = b * s.val
    conv_lhs =>
      rw [← t, ← mul_assoc, ← mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, one_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem
