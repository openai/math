module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Diagonal
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.IsBeta
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

@[expose] public section
noncomputable section

open AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Analytic Form Elliptic Kernel

namespace Params

variable {O : Orbit} (p : Params O)

/-- The row I. -/
def diffRows (u : (ZMod p.M)ˣ) : Rows p.M :=
  ⟨u.val, u.val * p.a, u.ne_zero, (u.isUnit.mul p.unit).ne_zero⟩

variable [GaloisTheory]

/-- The row R. -/
def leftRows (u : (ZMod p.M)ˣ) : Rows p.M :=
  ⟨u.val, u.val * (p.q : ZMod p.M), u.ne_zero, by simpa using p.q_ne⟩

/-- The row S. -/
def rightRows (u : (ZMod p.M)ˣ) : Rows p.M :=
  ⟨(p.diffRows u).s, (p.leftRows u).s, (p.diffRows u).hs, (p.leftRows u).hs⟩

theorem slash (u) : Slash (p.leftRows u) (p.rightRows u) p.D.val where
  mem := p.D.property
  r := by rw [p.D_val]; rfl
  s := by
    rw [p.D_val]
    change _ = u.val * (p.q : ZMod p.M) * p.a
    rw [mul_assoc, mul_comm (p.q : ZMod p.M), p.aq]
    rfl

theorem rows_sub (u) : SubRows (p.leftRows u) (p.rightRows u) (p.diffRows u) :=
  ⟨rfl, rfl, rfl⟩

theorem leftRows_neg (u) : p.leftRows (-u) = -p.leftRows u := by
  ext <;> simp [leftRows]

theorem rightRows_neg (u) : p.rightRows (-u) = -p.rightRows u := by
  ext <;> simp [rightRows, diffRows, leftRows]

omit [GaloisTheory] in
theorem conj_alpha (u) : conj (p.α u) = p.α (-u) := by
  have h : ∀ (n : ℕ), n ≠ 0 → ∀ z : ℂ, z^n = 1 → conj z = z^(-1 : ZMod n).val := by
    rintro (_|n) hn z hz
    · contradiction
    · rw [ZMod.val_neg_one, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz hn)]
      exact inv_eq_of_mul_eq_one_left (by simpa [pow_succ] using hz)
  exact p.gal Complex.conjAe.toRingEquiv (-1) (h _ (NeZero.ne _)) u |>.trans
    (congrArg p.α (neg_one_mul _))

variable (X : Model p.M) (m : ℕ)

def β (u : (ZMod p.M)ˣ) : QForm X.Y :=
  branch X m (p.diffRows u) (p.rightRows u)

theorem βDeg (u) : (p.β X m u).HasDeg 1 := branchDeg ..

theorem d_β (u) : d (p.β X m u) = 0 := d_branch ..

theorem isBeta (u) : p.IsBeta m X.toCurveModel u (p.β X m u) := by
  refine ⟨_, growth_dCoeff m (p.diffRows u) (p.rightRows u), fun z hz => ?_⟩
  have hs : SmoothAt UpperHalfPlane.ofComplex z := regAt_ofComplex hz
  refine (eval_pullGlobal (hg := fun _ => (X.chart_u_upper _).regAt) hs).symm.trans ?_
  change (upBase X (branch ..)).eval _ _ = _
  rw [up_branch, eval_beta _ _ _ hz]
  rfl

def normOne (m : ℕ) : ℂ := (tatePeriod ^ (m+2))⁻¹

def normTwo (m : ℕ) : ℂ := (normOne m)^2

omit [GaloisTheory] in
theorem conj_normTwo : conj (normTwo m) = normTwo m := by
  rw [normTwo, normOne, inv_pow, pow_right_comm, map_inv₀, map_pow, map_pow,
    conj_tatePeriod, neg_sq]

/-- Symbol differential. -/
def ω (R : Rows p.M) : QForm (X.kuga m) :=
  normOne m • eisen X m R

omit [GaloisTheory] in
theorem ωDeg (R) : (p.ω X m R).HasDeg (m+1) :=
  (eisenDeg ..).smul _

omit [GaloisTheory] in
theorem d_ω (R) : d (p.ω X m R) = 0 := by
  rw [ω, map_smul, d_eisen, smul_zero]

/-- The top form. -/
def crest : QForm (square X m) :=
  ∑ u, p.α u • prodForm (p.ω X m (p.leftRows u)) (p.ω X m (p.rightRows u))

theorem crestDeg : (p.crest X m).HasDeg ((m+1)+(m+1)) :=
  hasDeg_sum fun _ _ => (prodFormDeg (ωDeg ..) (ωDeg ..)).smul _

theorem d_crest : d (p.crest X m) = 0 := by
  simp [crest, prodForm_closed (d_ω ..) (d_ω ..)]

/-- Mediator: computes the difference of the crest with its conjugate. -/
def mediator : QForm (square X m) :=
  normTwo m • ∑ u, p.α u •
    (prodForm (primitive X m (p.leftRows u)) (bar (eisen X m (p.rightRows u))) +
      (-1 : ℂ)^(m+1) • prodForm (eisen X m (p.leftRows u)) (primitive X m (p.rightRows u)))

theorem mediatorDeg : (p.mediator X m).HasDeg (m+(m+1)) := by
  refine (hasDeg_sum (fun _ _ => ((prodFormDeg (primitiveDeg ..) (eisenDeg ..).bar).add
    (HasDeg.smul ?_ _)).smul _)).smul _
  rw [add_comm]
  exact prodFormDeg (eisenDeg ..) (primitiveDeg ..)

def crestRow (u : (ZMod p.M)ˣ) : QForm (square X m) :=
  prodForm (eisen X m (p.leftRows u)) (eisen X m (p.rightRows u))

theorem crestRow_neg (u) : p.crestRow X m (-u) = p.crestRow X m u := by
  rw [crestRow, leftRows_neg, rightRows_neg, eisen_neg, eisen_neg, prodForm_smul,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  rfl

theorem crest_eq : p.crest X m = normTwo m • ∑ u, p.α u • p.crestRow X m u := by
  simp only [crest, ω, prodForm_smul, ← sq, normTwo, Finset.smul_sum, crestRow]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem bar_crest : bar (p.crest X m) = normTwo m • ∑ u, p.α u • bar (p.crestRow X m u) := by
  rw [crest_eq, bar_smul, conj_normTwo, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun u => by
    simp [crestRow_neg, bar_smul, conj_alpha]

theorem d_mediator : d (p.mediator X m) = p.crest X m - bar (p.crest X m) := by
  rw [bar_crest, crest_eq, mediator, map_smul, map_sum, ← smul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul, ← smul_sub, crestRow, bar_prodForm]
  congr 1
  apply productRule m
  · rw [← QPull_d, d_eisen, map_zero]
  · rw [← QPull_d, d_bar, d_eisen, map_zero, map_zero]
  · exact (eisenDeg ..).pull ..
  all_goals rw [← QPull_d, d_primitive, map_sub]

variable (z : FreeAbelianGroup ℤ)

private theorem dropLeft (u) :
    eisen X m (p.leftRows u) - QPull (X.kDiamond p.D m) (eisen X m (p.leftRows u)) =
      eisen X m (p.diffRows u) := by
  rw [diamond_eisen _ _ _ _ _ (p.slash u), sub_eisen _ _ (p.rows_sub u)]

theorem diagonal_crest : formPull (diagonal X m p.D z) (p.crest X m) = 0 := by
  have e (u) : formPull (diagonal X m p.D z) (p.crestRow X m u) = 0 := by
    rw [crestRow, formPull_diagonal _ _ (scale_eisen X m _) (scale_eisen X m _),
      dropLeft, eisen_mul, smul_zero]
  simp [crest_eq, e]

def multiplier (m : ℕ) (z : FreeAbelianGroup ℤ) : ℚ :=
  (weight m z : ℚ)^2 * signVolume m

omit [GaloisTheory] in
theorem multiplier_ne (h : weight m z ≠ 0) : multiplier m z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr h)) (signVolume_ne _)

/-- The regulator product formula. -/
theorem diagonal_mediator :
    formPull (diagonal X m p.D z) (p.mediator X m) =
      normTwo m • (multiplier m z : ℂ) •
        ∑ u, p.α u • (QPull (X.kBase m) (p.β X m u) * flatVolume X m) := by
  rw [mediator, map_smul, map_sum, Finset.smul_sum (r := (multiplier m z : ℂ))]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul, map_add, map_smul,
    formPull_diagonal _ _ (scale_primitive X m _) (Scales.bar (scale_eisen X m _)),
    diamond_primitive _ _ _ _ _ (p.slash u), sub_primitive _ _ (p.rows_sub u),
    formPull_diagonal _ _ (scale_eisen X m _) (scale_primitive X m _), dropLeft]
  rw [smul_comm ((-1 : ℂ)^_), ← smul_add, branch_eqn,
    smul_comm (multiplier m z : ℂ), smul_smul ((weight m z : ℂ)^2)]
  simp [multiplier, β]

end Params

end OAI.NumberTheory.Transcendence.MixedTate.Modular
