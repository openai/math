module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts
import Mathlib.Data.Int.AbsoluteValue

/-!
# Singular value decomposition for the nonarchimedean sup norm

A full-row-rank matrix factors into an isometry, a diagonal matrix and a
matrix with a nonexpanding right inverse. The norm section allows us to
choose the diagonal from the logarithms of its norms. The proof maximizes
the number of isolated nonzero entries under integral changes of basis.
A remaining nonzero block admits a further pivot at an entry of maximal norm.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence

open Matrix Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Schanuel.Presentation

variable [HasFullValueGroup] {X Y Z : Type}

namespace PadicSchanuel.LocalWeights.EntrywiseNormBound

lemma mul₁ [Fintype Y] {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}
    (h : EntrywiseNormBound M 1) (g : EntrywiseNormBound N 1) : EntrywiseNormBound (M * N) 1 := by simpa using h.mul g

lemma ν_det_le_one [Fintype X] [DecidableEq X] {M : Matrix X X ℂ}
    (h : EntrywiseNormBound M 1) : ν M.det ≤ 1 := by
  rw [det_apply]
  refine UltrametricAbsoluteValue.sum_le _ zero_le_one (fun σ _ => ?_)
  rw [ν.map_units_int_smul, map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => ν.nonneg _) (fun _ _ => h.2 ..)

end PadicSchanuel.LocalWeights.EntrywiseNormBound

namespace Schanuel.Spectrum

variable [Fintype X] [Fintype Y] [Fintype Z]

open scoped Classical

structure ValuedOrthonormalRows (M : Matrix X Y ℂ) : Prop where
  op : EntrywiseNormBound M 1
  retract : ∃ N : Matrix Y X ℂ, EntrywiseNormBound N 1 ∧ M * N = 1

namespace ValuedOrthonormalRows

variable {M : Matrix X Y ℂ} {A : Matrix X X ℂ}

omit [Fintype X] in
lemma mk' [DecidableEq X] (op : EntrywiseNormBound M 1)
    (r : ∃ N : Matrix Y X ℂ, EntrywiseNormBound N 1 ∧ M * N = 1) : ValuedOrthonormalRows M :=
  ⟨op, by convert r⟩

omit [Fintype X] in
lemma retract' [DecidableEq X] (h : ValuedOrthonormalRows M) :
    ∃ N : Matrix Y X ℂ, EntrywiseNormBound N 1 ∧ M * N = 1 := by
  convert h.retract

lemma surj (h : ValuedOrthonormalRows M) : Surj M := by
  obtain ⟨N, _, e⟩ := h.retract
  exact mulVec_surjective_iff_exists_right_inverse.mpr ⟨N, e⟩

omit [Fintype X] in
lemma probe {f : X → Y} (hf : Function.Injective f) : ValuedOrthonormalRows (probe f) := by
  refine ⟨probe_opₚ _, _, (probe_opₚ f).transpose, ?_⟩
  rw [probe_mul]
  ext
  simp [probe_apply, hf.eq_iff, Matrix.one_apply, eq_comm]

omit [Fintype X] in
lemma mul {N : Matrix Y Z ℂ} (h : ValuedOrthonormalRows M) (k : ValuedOrthonormalRows N) : ValuedOrthonormalRows (M * N) := by
  obtain ⟨R, hr, er⟩ := h.retract
  obtain ⟨S, hs, es⟩ := k.retract
  refine ⟨h.op.mul₁ k.op, _, hs.mul₁ hr, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc M, es, Matrix.mul_one, er]

lemma one [DecidableEq X] : ValuedOrthonormalRows (1 : Matrix X X ℂ) :=
  .mk' EntrywiseNormBound.one ⟨_, EntrywiseNormBound.one, Matrix.one_mul _⟩

lemma diag [DecidableEq X] {f : X → ℂ} (h : ∀ i, ν (f i) = 1) : ValuedOrthonormalRows (diagonal f) := by
  refine .mk' (EntrywiseNormBound.diagonal _ zero_le_one (fun i => (h i).le))
    ⟨diagonal (fun i => (f i)⁻¹), EntrywiseNormBound.diagonal _ zero_le_one (fun i => by simp [h]), ?_⟩
  have hn (i) : f i ≠ 0 := fun e => by simpa [e] using h i
  simp [diagonal_mul_diagonal, hn]

lemma inverse [DecidableEq X] (h : ValuedOrthonormalRows A) :
    ∃ B, ValuedOrthonormalRows B ∧ A * B = 1 ∧ B * A = 1 := by
  obtain ⟨B, op, e⟩ := h.retract'
  have e' := mul_eq_one_comm.mp e
  exact ⟨B, .mk' op ⟨_, h.op, e'⟩, e, e'⟩

lemma transpose (h : ValuedOrthonormalRows A) : ValuedOrthonormalRows Aᵀ := by
  obtain ⟨B, k, _, e⟩ := h.inverse
  exact ⟨h.op.transpose, _, k.op.transpose, by rw [← transpose_mul, e, transpose_one]⟩

lemma det [DecidableEq X] (h : ValuedOrthonormalRows A) : ν A.det = 1 := by
  obtain ⟨B, op, e⟩ := h.retract'
  apply le_antisymm h.op.ν_det_le_one
  calc
    (1 : ℝ) = ν A.det * ν B.det := by rw [← map_mul, ← det_mul, e, det_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right (ν.nonneg _) op.ν_det_le_one

end ValuedOrthonormalRows

variable [DecidableEq X]

def keysₚ (v : X → ℝ) : Matrix X X ℂ := diagonal fun i => HasFullValueGroup.exp (v i)

/-- ScoreSystem LogSVD. -/
structure ValuedSVD (M : Matrix X Y ℂ) where
  pitch : X → ℝ
  left : Matrix X X ℂ
  right : Matrix X Y ℂ
  left_mul : ValuedOrthonormalRows left
  right_mul : ValuedOrthonormalRows right
  eq_mul : M = left * keysₚ pitch * right

section keys
variable (v w : X → ℝ)

omit [Fintype X] in
@[simp] lemma keys_zeroₚ : keysₚ (0 : X → ℝ) = 1 := by simp [keysₚ]

lemma keys_addₚ : keysₚ (v + w) = keysₚ v * keysₚ w := by
  simp [keysₚ, diagonal_mul_diagonal, HasFullValueGroup.exp_add]

@[simp] lemma keys_neg_mulₚ : keysₚ (-v) * keysₚ v = 1 := by
  rw [← keys_addₚ, neg_add_cancel, keys_zeroₚ]

@[simp] lemma keys_mul_negₚ : keysₚ v * keysₚ (-v) = 1 := by
  rw [← keys_addₚ, add_neg_cancel, keys_zeroₚ]

lemma ν_det_keys : ν (keysₚ v).det = Real.exp (∑ i, v i) := by
  simp [keysₚ, Real.exp_sum, map_prod]

lemma keys_surjₚ : Surj (keysₚ v) :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, keys_mul_negₚ _⟩

end keys

/-! ### Pivot lemma -/
section

private lemma exists_shear (i : X) (a : X → ℂ) (ha : a i = 0) (h : ∀ k, ν (a k) ≤ 1) :
    ∃ U : Matrix X X ℂ, ValuedOrthonormalRows U ∧
      ∀ {Z : Type} (M : Matrix X Z ℂ) k l,
        (U * M) k l = M k l - a k * M i l := by
  let A := vecMulVec a (Pi.single i 1)
  have hm {Z : Type} (M : Matrix X Z ℂ) k l :
      (A * M) k l = a k * M i l := by simp [A, vecMulVec_apply, Matrix.mul_apply, Pi.single_apply]
  have hop : EntrywiseNormBound A 1 := by
    refine ⟨zero_le_one, fun k l => ?_⟩
    by_cases e : l = i <;> simp [A, vecMulVec_apply, e, h]
  have hz : A * A = 0 := by
    ext k l
    rw [hm]
    simp [A, vecMulVec_apply, ha]
  refine ⟨1 - A, ValuedOrthonormalRows.mk' (by simpa [sub_eq_add_neg] using EntrywiseNormBound.one.add_same hop.neg)
    ⟨_, EntrywiseNormBound.one.add_same hop, ?_⟩, ?_⟩
  · simp [sub_mul, mul_add, hz]
  · intros
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hm]

private def dots (M : Matrix X Y ℂ) : Set (X × Y) := {p |
  M p.1 p.2 ≠ 0 ∧ (∀ k, k ≠ p.1 → M k p.2 = 0) ∧ (∀ l, l ≠ p.2 → M p.1 l = 0)}

variable [DecidableEq Y]

private lemma add_dot (M : Matrix X Y ℂ) {x : X} {y : Y}
    (h : M x y ≠ 0) (hbad : (x,y) ∉ dots M) :
    ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ), ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧ dots M ⊂ dots (U * M * V) := by
  obtain ⟨⟨i,j⟩, hn, max⟩ := ((dots M)ᶜ).exists_max_image
    (fun p => ν (M p.1 p.2)) (Set.toFinite _) ⟨_, hbad⟩
  change (i,j) ∉ dots M at hn
  have hp : 0 < ν (M i j) := lt_of_lt_of_le (ν.pos h) (max _ hbad)
  have nz : M i j ≠ 0 := fun e => by simp [e] at hp
  have away {k l} (ht : (k,l) ∈ dots M) : i ≠ k ∧ j ≠ l := by
    constructor
    · rintro rfl
      apply nz
      exact ht.2.2 _ (by rintro rfl; exact hn ht)
    · rintro rfl
      apply nz
      exact ht.2.1 _ (by rintro rfl; exact hn ht)
  let a k := if k = i then 0 else M k j / M i j
  let b l := if l = j then 0 else M i l / M i j
  obtain ⟨U, hU, eU⟩ := exists_shear i a (by simp [a]) (fun k => by
    by_cases e : k = i
    · simp [a, e]
    · simp only [a, ite_eq_right e, map_div₀]
      exact (div_le_one hp).mpr (max (k,j) (fun h => (away h).2 rfl)))
  obtain ⟨V, hV, eV⟩ := exists_shear j b (by simp [b]) (fun l => by
    by_cases e : l = j
    · simp [b, e]
    · simp only [b, ite_eq_right e, map_div₀]
      exact (div_le_one hp).mpr (max (i,l) (fun h => (away h).1 rfl)))
  let N := U * M * Vᵀ
  refine ⟨U, Vᵀ, hU, hV.transpose, ?_⟩
  have form (k l) :
      N k l = M k l - a k * M i l - b l * (M k j - a k * M i j) := by
    change (U * M * Vᵀ)ᵀ l k = _
    rw [transpose_mul, transpose_transpose, eV, transpose_apply, transpose_apply, eU, eU]
  have gain : (i, j) ∈ dots N := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [form, a, b]
    · change ∀ k, k ≠ i → N k j = 0
      intro k e
      simp [form, a, b, e, div_mul_cancel₀ _ nz]
    · change ∀ l, l ≠ j → N i l = 0
      intro l e
      simp [form, a, b, e, div_mul_cancel₀ _ nz]
  refine ⟨?_, fun e => hn (e gain)⟩
  rintro ⟨k, l⟩ hkl
  obtain ⟨hi,hj⟩ := away hkl
  have ri : M i l = 0 := hkl.2.1 _ hi
  have cj : M k j = 0 := hkl.2.2 _ hj
  have row (l) : N k l = M k l := by simp [form, a, cj]
  have col (k) : N k l = M k l := by simp [form, b, ri]
  change (k,l) ∈ dots N
  simpa only [dots, Set.mem_ofPred_eq, row, col] using hkl

private lemma dots_diag (M : Matrix X Y ℂ) :
    ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ), ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧
      ∀ i j, (U * M * V) i j ≠ 0 → (i,j) ∈ dots (U*M*V) := by
  let D : Set (Set (X × Y)) := {d | ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ),
    ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧ d = dots (U*M*V)}
  obtain ⟨d, ⟨U,V,hU,hV,rfl⟩, max⟩ := D.toFinite.exists_maximal
    ⟨_,1,1,.one,.one,rfl⟩
  refine ⟨U,V,hU,hV, fun i j h => ?_⟩
  by_contra he
  obtain ⟨A,B,hA,hB,g⟩ := add_dot _ h he
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, Matrix.mul_assoc _ V] at g
  exact g.2 (max ⟨_,_,hA.mul hU,hV.mul hB,rfl⟩ g.1)

end

namespace ValuedSVD

variable {M : Matrix X Y ℂ}

def iso (M : Matrix X Y ℂ) (h : ValuedOrthonormalRows M) : ValuedSVD M where
  pitch := 0
  left := 1
  right := M
  left_mul := .one
  right_mul := h
  eq_mul := by simp

/-- The slightly stronger output of elimination, useful also to
complete unit rows to a full isometry matrix. -/
theorem exists_picked (h : Surj M) :
    ∃ (s : ValuedSVD M) (f : X → Y) (V : Matrix Y Y ℂ),
      Function.Injective f ∧ ValuedOrthonormalRows V ∧ s.right = probe f * V := by
  obtain ⟨A,B,hA,hB,hd⟩ := dots_diag M
  let D := A * M * B
  have h_surj : Surj D := (hA.surj.mul h).mul hB.surj
  have (i : X) : ∃ j, D i j ≠ 0 := by
    obtain ⟨v,hv⟩ := h_surj (fun _ => 1)
    by_contra! hz
    simpa [mulVec, dotProduct, hz] using congrFun hv i
  choose f hf using this
  have hinj : Function.Injective f := by
    intro i k e
    by_contra ne
    apply hf i
    rw [e]
    exact (hd _ _ (hf k)).2.1 _ ne
  let a i := D i (f i)
  let v i := Real.log (ν (a i))
  let u i := a i / HasFullValueGroup.exp (v i)
  have hu : ValuedOrthonormalRows (diagonal u) := ValuedOrthonormalRows.diag (fun i => by
    have hp : 0 < ν (a i) := ν.pos (hf i)
    simp [u, v, Real.exp_log hp, hp.ne'])
  have e : A * M * B = diagonal u * keysₚ v * probe f := by
    ext i j
    rw [keysₚ, diagonal_mul_diagonal, diagonal_mul, probe_apply]
    unfold u
    rw [div_mul_cancel₀ _ (HasFullValueGroup.exp_ne_zero _)]
    split
    · subst j; rw [mul_one]
    · rw [mul_zero]
      exact (hd _ _ (hf i)).2.2 _ (Ne.symm ‹_›)
  obtain ⟨U,hU,_,eu⟩ := hA.inverse
  obtain ⟨V,hV,ev,_⟩ := hB.inverse
  have eq : M = U * diagonal u * keysₚ v * (probe f * V) := by
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, ← Matrix.mul_assoc _ (probe f), ← e,
      Matrix.mul_assoc _ B, ev, Matrix.mul_one, ← Matrix.mul_assoc, eu, Matrix.one_mul]
  exact ⟨⟨v, _, _, hU.mul hu, (ValuedOrthonormalRows.probe hinj).mul hV, eq⟩,f,V,hinj,hV,rfl⟩

def choose (M : Matrix X Y ℂ) (h : Surj M) : ValuedSVD M :=
  (exists_picked h).choose

theorem surjective (s : ValuedSVD M) : Surj M := by
  rw [s.eq_mul]
  exact (s.left_mul.surj.mul (keys_surjₚ _)).mul s.right_mul.surj

/-- Bounds on pitch via matrix and right inverse. -/
theorem abs_pitch_le (s : ValuedSVD M) {a : ℝ} (hM : matrixMaxNorm M ≤ Real.exp a)
    {N : Matrix Y X ℂ} (e : M * N = 1) (hN : matrixMaxNorm N ≤ Real.exp a)
    (i : X) : |s.pitch i| ≤ a := by
  obtain ⟨U,hU,eu,eu'⟩ := s.left_mul.inverse
  obtain ⟨V,hV,ev⟩ := s.right_mul.retract'
  have side (v : X → ℝ) (h : EntrywiseNormBound (keysₚ v) (Real.exp a)) :
      v i ≤ a := by simpa [keysₚ] using h.2 i i
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    apply side (-s.pitch)
    have hU' : U = keysₚ s.pitch * s.right * N := by
      calc U
        _ = U * (M * N) := by rw [e, Matrix.mul_one]
        _ = _ := by
          conv_lhs => rw [s.eq_mul]
          simp only [← Matrix.mul_assoc, eu', Matrix.one_mul]
    have hinv : keysₚ (-s.pitch) = s.right * N * s.left := by
      calc _
        _ = keysₚ (-s.pitch) * (U * s.left) := by rw [eu', Matrix.mul_one]
        _ = _ := by rw [hU']; simp [← Matrix.mul_assoc]
    rw [hinv]
    simpa using (s.right_mul.op.mul ((entrywiseNormBound_iff ..).mpr hN)).mul s.left_mul.op
  · apply side s.pitch
    have h : keysₚ s.pitch = U * M * V := by
      conv_rhs => rw [s.eq_mul]
      simp only [← Matrix.mul_assoc, eu', Matrix.one_mul]
      rw [Matrix.mul_assoc, ev, Matrix.mul_one]
    rw [h]
    simpa using (hU.op.mul ((entrywiseNormBound_iff ..).mpr hM)).mul hV

end ValuedSVD

/-- Log-volume via max determinant after pairing with integral columns.
See `depth_split` for the attainment and formula. -/
def depthₚ (M : Matrix X Y ℂ) : ℝ :=
  Real.log (sSup {r : ℝ | ∃ V : Matrix Y X ℂ, EntrywiseNormBound V 1 ∧ r = ν (M * V).det})

lemma depth_split {A : Matrix X X ℂ} {U : Matrix X Y ℂ}
    (h : ValuedOrthonormalRows U) :
    depthₚ (A * U) = Real.log (ν A.det) := by
  apply congrArg Real.log
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨V,op,e⟩ := h.retract'
    exact ⟨V,op,by rw [Matrix.mul_assoc, e, Matrix.mul_one]⟩
  · rintro _ ⟨V,op,rfl⟩
    rw [Matrix.mul_assoc, det_mul, map_mul]
    exact mul_le_of_le_one_right (ν.nonneg _) (h.op.mul₁ op).ν_det_le_one

lemma depth_of_isoₚ (M : Matrix X Y ℂ) (h : ValuedOrthonormalRows M) : depthₚ M = 0 := by
  simpa using depth_split (A := 1) h

lemma depth_squareₚ (M : Matrix X X ℂ) : depthₚ M = Real.log (ν M.det) := by
  simpa using depth_split (A := M) .one

lemma ValuedSVD.depth_eq {M : Matrix X Y ℂ} (s : ValuedSVD M) :
    depthₚ M = ∑ i, s.pitch i := by
  conv_lhs => rw [s.eq_mul]
  rw [depth_split s.right_mul, det_mul, map_mul, s.left_mul.det, one_mul,
    ν_det_keys, Real.log_exp]

lemma depth_mulₚ {A : Matrix X X ℂ} {M : Matrix X Y ℂ}
    (h : Surj A) (g : Surj M) : depthₚ (A * M) = depthₚ A + depthₚ M := by
  let s := ValuedSVD.choose M g
  rw [s.eq_mul, ← Matrix.mul_assoc A, depth_split s.right_mul,
    depth_split s.right_mul, depth_squareₚ, det_mul, map_mul]
  apply Real.log_mul
  · rw [Surj, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det] at h
    exact (ν.pos h.ne_zero).ne'
  · rw [det_mul, map_mul, s.left_mul.det, ν_det_keys]
    positivity

omit [Fintype X] [DecidableEq X] in
lemma ValuedOrthonormalRows.of_mul {B : Matrix X Y ℂ} {M : Matrix Y Z ℂ}
    (h : ValuedOrthonormalRows M) (g : ValuedOrthonormalRows (B * M)) : ValuedOrthonormalRows B := by
  obtain ⟨N,op,e⟩ := h.retract
  have hB : EntrywiseNormBound B 1 := by simpa [Matrix.mul_assoc, e] using g.op.mul₁ op
  obtain ⟨N',op',e'⟩ := g.retract
  exact ⟨hB, _, h.op.mul₁ op', (Matrix.mul_assoc ..).symm.trans e'⟩

theorem ValuedSVD.right_change {A : Matrix X X ℂ} {M N : Matrix X Y ℂ}
    (s : ValuedSVD M) (t : ValuedSVD N) (h : N = A * M) :
    ∃ R : Matrix X X ℂ, ValuedOrthonormalRows R ∧ t.right = R * s.right := by
  obtain ⟨C,e⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (t.left_mul.surj.mul (keys_surjₚ t.pitch))
  have he : t.right = (C * (A * (s.left * keysₚ s.pitch))) * s.right := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc A, ← s.eq_mul, ← h]
    conv_rhs => rw [t.eq_mul]
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp e, Matrix.one_mul]
  exact ⟨_, s.right_mul.of_mul (he ▸ t.right_mul), he⟩

end Schanuel.Spectrum
end OAI.NumberTheory.Transcendence
