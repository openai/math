module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.RowVolume
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowSpace

/-!
# Row formulas

Finite linear algebra, the empirical switch estimate.
Combining prior arch and nonarch LogSVD theory; as in
*p-adic Schanuel* §7 at finite place the case of joined columns is
calculated directly (max-plus). At infinity use prior
PeriodRelations `depth_switch_bounds`. Includes adaptations from
both prior `LogSVD` files.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Matrix
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Spectrum OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X]

namespace ValuationType
variable {f : ValuationType} {M : Matrix X Y ℂ} {p : X → ℝ}

section
variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup]

private theorem col_fresh {U : Matrix X Y ℂ} {V : Matrix X Z ℂ}
    (hu : ValuedOrthonormalRows U) (hv : ValuedOrthonormalRows V) {r s : X → ℝ}
    (h : ∀ i, max (r i) (s i) = 0) :
    ValuedOrthonormalRows (fromCols (keysₚ r * U) (keysₚ s * V)) := by
  let R (i : X) : ℂ := if r i = 0 then 1 else 0
  let S (i : X) : ℂ := if r i = 0 then 0 else 1
  obtain ⟨U',hu',eu⟩ := hu.retract'
  obtain ⟨V',hv',ev⟩ := hv.retract'
  refine ValuedOrthonormalRows.mk' ⟨zero_le_one,?_⟩
    ⟨fromRows (U' * diagonal R) (V' * diagonal S), ⟨zero_le_one,?_⟩, ?_⟩
  · have hr : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound (keysₚ r) 1 :=
      .diagonal _ zero_le_one fun i => by simpa using le_of_max_le_left (h i).le
    have hs : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound (keysₚ s) 1 :=
      .diagonal _ zero_le_one fun i => by simpa using le_of_max_le_right (h i).le
    rintro i (j|j)
    · exact (hr.mul₁ hu.op).2 i j
    · exact (hs.mul₁ hv.op).2 i j
  · rintro (i|i) j
    · exact (hu'.mul₁ (.diagonal R zero_le_one fun k => by unfold R; split <;> simp)).2 i j
    · exact (hv'.mul₁ (.diagonal S zero_le_one fun k => by unfold S; split <;> simp)).2 i j
  · rw [fromCols_mul_fromRows, Matrix.mul_assoc, ←Matrix.mul_assoc U, eu, Matrix.one_mul,
      Matrix.mul_assoc, ←Matrix.mul_assoc V, ev, Matrix.one_mul,
      keysₚ, keysₚ, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
    convert diagonal_one with i
    by_cases e : r i = 0
    · simp [R, S, e]
    · have d : s i = 0 := by grind
      simp [R, S, e, d]

/-- The join matrix has the expected pitch multiset. -/
public theorem Pitched.padded {box : DenseValueField}
    (h : (frost box).Pitched M p) :
    (frost box).Pitched (fromCols (1 : Matrix X X ℂ) M) (fun i => max (p i) 0) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨L,v,e,_⟩ := s.left_mul.inverse
  let q i := max (s.pitch i) 0
  have hp (i) : max ((-q) i) ((s.pitch - q) i) = 0 := by
    simp only [q, Pi.neg_apply, Pi.sub_apply]
    grind
  refine ⟨⟨q, s.left, _, s.left_mul, col_fresh v s.right_mul hp, ?_⟩, rfl⟩
  rw [mul_fromCols, Matrix.mul_assoc, ← Matrix.mul_assoc (keysₚ q),
    keys_mul_negₚ, Matrix.one_mul, e, Matrix.mul_assoc,
    ← Matrix.mul_assoc (keysₚ q), ←keys_addₚ, add_sub_cancel,
    ← Matrix.mul_assoc, ← s.eq_mul]

end

open Presentation

/-- Coisometric. -/
@[expose] public def Fresh (f : ValuationType) (M : Matrix X Y ℂ) : Prop :=
  match f with
  | .arch => TensorBound.OrthonormalRows M
  | @ValuationType.frost _ _ => ValuedOrthonormalRows M

public theorem Fresh.one : f.Fresh (1 : Matrix X X ℂ) := by
  cases f
  · exact TensorBound.OrthonormalRows.one
  · exact ValuedOrthonormalRows.one

omit [DecidableEq X] in
public theorem Fresh.mul {N : Matrix Y Z ℂ}
    (h : f.Fresh M) (g : f.Fresh N) : f.Fresh (M * N) := by
  cases f
  · exact TensorBound.OrthonormalRows.mul h g
  · exact ValuedOrthonormalRows.mul h g

public theorem Fresh.diag {z : X → ℂ} (h : ∀ i, f.v (z i) = 1) :
    f.Fresh (diagonal z) := by
  cases f
  · apply TensorBound.fresh_iff.mpr
    -- as in MaxwellSplit.inverts_of_norm (tiny, adapting locally for imports)
    have hf : ∀ i, ‖z i‖ = 1 := h
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
  · exact ValuedOrthonormalRows.diag h

public theorem Fresh.has_retract (h : f.Fresh M) :
    f.On M 1 ∧ ∃ R : Matrix Y X ℂ, f.On R 1 ∧ M * R = 1 := by
  classical
  cases f
  · have e := TensorBound.fresh_iff.mp h
    have u := Spectrum.norm_le_one e
    exact ⟨on_arch.mpr u,Mᴴ,on_arch.mpr (by rwa [l2_opNorm_conjTranspose]),e⟩
  · exact ⟨ValuedOrthonormalRows.op h, ValuedOrthonormalRows.retract' h⟩

/-- Scalar for the full value group. Not period- or K-constrained. -/
@[expose] public noncomputable def exactKey (f : ValuationType) (x : ℝ) : ℂ :=
  match f with
  | .arch => Real.exp x
  | @ValuationType.frost _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.exp x

@[simp] public theorem exact_key (x : ℝ) : f.v (f.exactKey x) = Real.exp x := by
  cases f
  · exact Complex.norm_of_nonneg (Real.exp_pos _).le
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.ν_exp _

public theorem key_ne (x : ℝ) : f.exactKey x ≠ 0 := by
  intro e
  have : (0 : ℝ) < f.v (f.exactKey x) := by rw [exact_key]; positivity
  simp [e] at this

public theorem pitches :
    f.Pitched M p ↔
    ∃ (L : Matrix X X ℂ) (R : Matrix X Y ℂ),
      f.Fresh L ∧ f.Fresh R ∧ M = L * diagonal (fun i => f.exactKey (p i)) * R := by
  cases f
  · constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,_,TensorBound.fresh_iff.mpr s.left_mul,TensorBound.fresh_iff.mpr s.right_mul,s.eq_mul⟩
    · rintro ⟨L,R,l,r,e⟩
      exact ⟨⟨p,L,R,TensorBound.fresh_iff.mp l,TensorBound.fresh_iff.mp r,e⟩,rfl⟩
  · constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,_,s.left_mul,s.right_mul,s.eq_mul⟩
    · rintro ⟨L,R,l,r,e⟩
      exact ⟨⟨p,L,R,l,r,e⟩,rfl⟩

public theorem pitched_factor {L : Matrix X X ℂ} {R : Matrix X Y ℂ} {d : X → ℂ}
    (l : f.Fresh L) (r : f.Fresh R) (hd : ∀ i, f.v (d i) = Real.exp (p i))
    (e : M = L * diagonal d * R) : f.Pitched M p := by
  let u i := d i / f.exactKey (p i)
  have eq (i) : u i * f.exactKey (p i) = d i := div_mul_cancel₀ _ (key_ne _)
  have v (i) : f.v (u i) = 1 := by simp [u, hd, Real.exp_ne_zero]
  refine pitches.mpr ⟨_, R, l.mul (.diag v), r, ?_⟩
  rw [Matrix.mul_assoc L, diagonal_mul_diagonal]
  simpa only [eq] using e

public theorem pitched_diag {d : X → ℂ} (hd : ∀ i, d i ≠ 0) :
    f.Pitched (diagonal d) (fun i => Real.log (f.v (d i))) :=
  pitched_factor (d := d) .one .one (fun i => (Real.exp_log (f.v.pos (hd i))).symm) (by simp)

namespace Pitched

public theorem scale (h : f.Pitched M p) {z : ℂ} (hz : z ≠ 0) :
    f.Pitched (z • M) (fun i => Real.log (f.v z) + p i) := by
  obtain ⟨L,R,l,r,rfl⟩ := pitches.mp h
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  exact pitched_factor l r (fun i => by simp [Real.exp_add, Real.exp_log (f.v.pos hz)]) rfl

public theorem surj (h : f.Pitched M p) : Surj M := by
  cases f <;> obtain ⟨s,-⟩ := h <;> exact s.surjective

public theorem rowLog_eq (h : f.Pitched M p) : f.rowLog M = ∑ i, p i := by
  cases f <;> obtain ⟨s,rfl⟩ := h <;> exact s.depth_eq

public theorem abs_le (h : f.Pitched M p) {N : Matrix Y X ℂ} {a : ℝ}
    (hm : f.On M (Real.exp a)) (e : M * N = 1) (hn : f.On N (Real.exp a)) (i : X) :
    |p i| ≤ a := by
  classical
  cases f <;> obtain ⟨s,rfl⟩ := h
  · exact s.abs_pitch_le (on_arch.mp hm) e (on_arch.mp hn) i
  · exact s.abs_pitch_le ((PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp hm) e ((PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp hn) i

open scoped Kronecker

omit [Fintype X] [Fintype Z] in
private theorem fresh_tensor [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] [DecidableEq Z]
    {N : Matrix Z W ℂ} (h : ValuedOrthonormalRows M) (g : ValuedOrthonormalRows N) :
    ValuedOrthonormalRows (M ⊗ₖ N) := by
  obtain ⟨R,l,e⟩ := h.retract'
  obtain ⟨S,k,d⟩ := g.retract'
  exact .mk' (by simpa using h.op.kronecker g.op)
    ⟨R ⊗ₖ S, by simpa using l.kronecker k,
      by rw [← mul_kronecker_mul, e, d, one_kronecker_one]⟩

public theorem tensor [DecidableEq Z]
    {N : Matrix Z W ℂ} {q : Z → ℝ}
    (h : f.Pitched M p) (g : f.Pitched N q) :
    f.Pitched (M ⊗ₖ N) (fun i => p i.1 + q i.2) := by
  cases f
  · obtain ⟨s,rfl⟩ := h
    obtain ⟨t,rfl⟩ := g
    exact ⟨s.kron t,rfl⟩
  · obtain ⟨L,R,l,r,rfl⟩ := pitches.mp h
    obtain ⟨P,Q,u,v,rfl⟩ := pitches.mp g
    refine pitches.mpr ⟨_,_,fresh_tensor l u,fresh_tensor r v,?_⟩
    simp only [mul_kronecker_mul, exactKey, diagonal_kronecker_diagonal, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.exp_add]

end Pitched

public theorem pitched (f : ValuationType) (h : Surj M) : ∃ p, f.Pitched M p := by
  cases f
  · exact ⟨_,.choose _ h,rfl⟩
  · exact ⟨_,.choose _ h,rfl⟩

public theorem rowLog_square (f : ValuationType) (A : Matrix X X ℂ) :
    f.rowLog A = Real.log (f.v A.det) := by
  cases f
  · exact depth_square _
  · exact depth_squareₚ _

public theorem rowLog_mul (f : ValuationType) {A : Matrix X X ℂ}
    (h : Surj A) (g : Surj M) : f.rowLog (A * M) = f.rowLog A + f.rowLog M := by
  cases f
  · exact depth_mul_of_surjective (h.mul g)
  · exact depth_mulₚ h g

public theorem gram_pad (M : Matrix X Y ℂ) :
    let A := fromCols (1 : Matrix X X ℂ) M
    A * Aᴴ = 1 + M * Mᴴ := by
  simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

/-- Exact nonarchimedean, archimedean softplus error. -/
public theorem Pitched.rowLog_switch (h : f.Pitched M p) :
    let err := f.rowLog (fromCols (1 : Matrix X X ℂ) M) - ∑ i, max (p i) 0
    0 ≤ err ∧ err ≤ Fintype.card X * (Real.log 2 / 2) ∧ (f ≠ arch → err = 0) := by
  dsimp only
  cases f
  · obtain ⟨s,rfl⟩ := h
    obtain ⟨l,r⟩ := depth_switch_bounds s (gram_pad M)
    exact ⟨l,r,fun n => (n rfl).elim⟩
  · rw [h.padded.rowLog_eq, sub_self]
    exact ⟨le_rfl,by positivity,fun _ => rfl⟩

public theorem surj_pad (M : Matrix X Y ℂ) :
    Surj (fromCols (1 : Matrix X X ℂ) M) :=
  mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨fromRows 1 0, by simp [fromCols_mul_fromRows]⟩

open scoped BigOperators

public theorem Pitched.rowLog_call [Nonempty X] (h : f.Pitched M p)
    {t s : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z ≠ 0) (hs : t * Real.log (f.v z) = -s) :
    let err :=
      t * f.rowLog (fromCols (1 : Matrix X X ℂ) (z • M)) / Fintype.card X -
        𝔼 i, (t * p i - s)⁺
    0 ≤ err ∧ err ≤ t / 2 * Real.log 2 ∧ (f ≠ arch → err = 0) := by
  have claim (i) : (t * p i - s)⁺ = t * max (Real.log (f.v z) + p i) 0 := by
    rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_add, hs, neg_add_eq_sub]
    rfl
  dsimp only
  simp_rw [claim]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.mul_sum,
    ← sub_div, ← mul_sub]
  obtain ⟨l,r,e⟩ := (h.scale hz).rowLog_switch
  refine ⟨div_nonneg (mul_nonneg ht.le l) (by positivity),
    (div_le_iff₀ (by positivity)).mpr ?_,
    fun n => by rw [e n, mul_zero, zero_div]⟩
  exact (mul_le_mul_of_nonneg_left r ht.le).trans (by apply le_of_eq; ring)

/-- Finite empirical statement in *p-adic Schanuel* §7 with arbitrary old basis `A`, transition
`M`, attainable price. -/
public theorem Pitched.basis_rowLog_call [Nonempty X] (h : f.Pitched M p)
    {A : Matrix X X ℂ} (hA : Surj A)
    {t s : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z ≠ 0) (hs : t * Real.log (f.v z) = -s) :
    let err :=
      t * (f.rowLog (fromCols A (z • (A * M))) - f.rowLog A) / Fintype.card X -
        𝔼 i, (t * p i - s)⁺
    0 ≤ err ∧ err ≤ t / 2 * Real.log 2 ∧ (f ≠ arch → err = 0) := by
  rw [show fromCols A (z • (A * M)) =
      A * fromCols (1 : Matrix X X ℂ) (z • M) by
        rw [mul_fromCols, Matrix.mul_one, Matrix.mul_smul],
    rowLog_mul f hA (surj_pad _), add_sub_cancel_left]
  exact h.rowLog_call ht hz hs

end ValuationType
end OAI.NumberTheory.Transcendence.PeriodBounds
