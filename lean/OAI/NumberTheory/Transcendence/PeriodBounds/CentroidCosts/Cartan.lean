module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Row
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Split
import OAI.NumberTheory.Transcendence.Shared.Compound

/-!
# Cartan decomposition over a coefficient field

A descent refinement of prior PadicSchanuel PadicSchanuel.Lattices.ValuedDiagonalization.
Much code (dots proof) copied with changes for field control,
since the prior result doesn't constrain coefficients. As there,
incorporates earlier Schanuel Spectrum.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Matrix OAI.NumberTheory.Transcendence.Schanuel ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Spectrum Presentation

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

namespace CentroidCosts
variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] {K : Subfield ℂ}
/-! ### Pivot lemma -/
section

private lemma exists_shear (i : X) (a : X → ℂ) (haK : ∀ i, a i ∈ K)
    (ha : a i = 0) (h : ∀ k, ν (a k) ≤ 1) :
    ∃ U : Matrix X X ℂ, ValuedOrthonormalRows U ∧ InMat K U ∧
      ∀ {Z : Type} (M : Matrix X Z ℂ) k l,
        (U * M) k l = M k l - a k * M i l := by
  let A := vecMulVec a (Pi.single i 1)
  have hm {Z : Type} (M : Matrix X Z ℂ) k l :
      (A * M) k l = a k * M i l := by simp [A, vecMulVec_apply, Matrix.mul_apply, Pi.single_apply]
  have hop : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound A 1 := by
    refine ⟨zero_le_one, fun k l => ?_⟩
    by_cases e : l = i <;> simp [A, vecMulVec_apply, e, h]
  have hz : A * A = 0 := by
    ext k l
    rw [hm]
    simp [A, vecMulVec_apply, ha]
  refine ⟨1 - A, ValuedOrthonormalRows.mk' (by simpa [sub_eq_add_neg] using OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.one.add_same hop.neg)
    ⟨_, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.one.add_same hop, ?_⟩, InMat.sub .one ?_, ?_⟩
  · simp [sub_mul, mul_add, hz]
  · intro k l
    by_cases e : l = i <;> simp [A, vecMulVec_apply, e, haK]
  · intros
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hm]

private def dots (M : Matrix X Y ℂ) : Set (X × Y) := {p |
  M p.1 p.2 ≠ 0 ∧ (∀ k, k ≠ p.1 → M k p.2 = 0) ∧ (∀ l, l ≠ p.2 → M p.1 l = 0)}

variable [DecidableEq Y]

private lemma add_dot {M : Matrix X Y ℂ} (kM : InMat K M) {x : X} {y : Y}
    (h : M x y ≠ 0) (hbad : (x,y) ∉ dots M) :
    ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ), ValuedOrthonormalRows U ∧ InMat K U ∧ ValuedOrthonormalRows V ∧ InMat K V ∧
      dots M ⊂ dots (U * M * V) := by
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
  have ka k : a k ∈ K := iteInduction (fun _ => K.zero_mem) fun _ => K.div_mem (kM ..) (kM ..)
  have kb k : b k ∈ K := iteInduction (fun _ => K.zero_mem) fun _ => K.div_mem (kM ..) (kM ..)
  obtain ⟨U, hU, kU, eU⟩ := exists_shear i a ka (by simp [a]) (fun k => by
    by_cases e : k = i
    · simp [a, e]
    · simp only [a, ite_eq_right e, map_div₀]
      exact (div_le_one hp).mpr (max (k,j) (fun h => (away h).2 rfl)))
  obtain ⟨V, hV, kV, eV⟩ := exists_shear j b kb (by simp [b]) (fun l => by
    by_cases e : l = j
    · simp [b, e]
    · simp only [b, ite_eq_right e, map_div₀]
      exact (div_le_one hp).mpr (max (i,l) (fun h => (away h).1 rfl)))
  let N := U * M * Vᵀ
  refine ⟨U, Vᵀ, hU, kU, hV.transpose, kV.transpose, ?_⟩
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

private lemma dots_diag {M : Matrix X Y ℂ} (kM : InMat K M) :
    ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ), ValuedOrthonormalRows U ∧ InMat K U ∧ ValuedOrthonormalRows V ∧ InMat K V ∧
      ∀ i j, (U * M * V) i j ≠ 0 → (i,j) ∈ dots (U*M*V) := by
  let D : Set (Set (X × Y)) := {d | ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ),
    ValuedOrthonormalRows U ∧ InMat K U ∧ ValuedOrthonormalRows V ∧ InMat K V ∧ d = dots (U*M*V)}
  obtain ⟨d, ⟨U,V,hU,kU,hV,kV,rfl⟩, max⟩ := D.toFinite.exists_maximal
    ⟨_,1,1,.one,.one,.one,.one,rfl⟩
  refine ⟨U,V,hU,kU,hV,kV, fun i j h => ?_⟩
  by_contra he
  obtain ⟨A,B,hA,kA,hB,kB,g⟩ := add_dot ((kU.mul kM).mul kV) h he
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, Matrix.mul_assoc _ V] at g
  exact g.2 (max ⟨_,_,hA.mul hU,kA.mul kU,hV.mul hB,kV.mul kB,rfl⟩ g.1)

end

public theorem cartan [DecidableEq Y] {M : Matrix X Y ℂ}
    (kM : InMat K M) (h : Surj M) :
    ∃ (a : X → ℂ) (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) (f : X → Y),
      (∀ i, a i ∈ K) ∧ (∀ i, a i ≠ 0) ∧ InMat K U ∧ InMat K V ∧
      ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧ Function.Injective f ∧ M = U * diagonal a * probe f * V := by
  obtain ⟨A,B,hA,kA,hB,kB,hd⟩ := dots_diag kM
  let D := A * M * B
  have hh : Surj D := (hA.surj.mul h).mul hB.surj
  have (i : X) : ∃ j, D i j ≠ 0 := by
    obtain ⟨v,hv⟩ := hh (fun _ => 1)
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
  have e : A * M * B = diagonal a * probe f := by
    ext i j
    rw [diagonal_mul, probe_apply]
    split
    · subst j; rw [mul_one]
    · rw [mul_zero]
      exact (hd _ _ (hf i)).2.2 _ (Ne.symm ‹_›)
  obtain ⟨U,hU,eu',eu⟩ := hA.inverse
  obtain ⟨V,hV,ev,ev'⟩ := hB.inverse
  refine ⟨a,U,V,f,fun _ => (kA.mul kM).mul kB _ _, hf, kA.of_inverse eu eu',
    kB.of_inverse ev' ev,hU,hV,hinj, ?_⟩
  rw [Matrix.mul_assoc U, ←e, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, eu,
    Matrix.one_mul, Matrix.mul_assoc, ev, Matrix.mul_one]

end CentroidCosts

public theorem ValuationType.cartan {M : Matrix X Y ℂ} (f : ValuationType)
    (kM : InMat f.K M) (h : Surj M) :
    ∃ (a : X → ℂ) (U : Matrix X X ℂ) (V : Matrix X Y ℂ),
      (∀ i, a i ∈ f.K) ∧ (∀ i, a i ≠ 0) ∧ InMat f.K U ∧ InMat f.K V ∧
      f.Fresh U ∧ f.Fresh V ∧ M = U * diagonal a * V := by
  classical
  cases f with
  | arch =>
    obtain ⟨p,hp⟩ := ValuationType.arch.pitched h
    obtain ⟨L,R,l,r,e⟩ := ValuationType.pitches.mp hp
    exact ⟨_,_,_,fun _ => trivial,fun _ => key_ne _,.top,.top,l,r,e⟩
  | frost box =>
    obtain ⟨a,U,V,f,ka,ne,kU,kV,hU,hV,hf,rfl⟩ := CentroidCosts.cartan kM h
    refine ⟨a,U,probe f * V,ka,ne,kU, ?_,hU,(ValuedOrthonormalRows.probe hf).mul hV,Matrix.mul_assoc ..⟩
    rw [probe_mul]
    exact kV.submatrix _ _

namespace CentroidCosts

variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup]

private lemma qual {M : Matrix X Y ℂ} (h : ValuedOrthonormalRows M) :
    IsGreatest (Set.range fun f => ν (M.submatrix id f).det) 1 := by
  have up f : ν (M.submatrix id f).det ≤ 1 :=
    OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.ν_det_le_one ⟨zero_le_one, fun i j => h.op.2 i (f j)⟩
  refine ⟨?_, Set.forall_mem_range.mpr up⟩
  obtain ⟨single⟩ := Function.Embedding.nonempty_of_card_le h.surj.card_le
  have : Nonempty (X → Y) := ⟨single⟩
  obtain ⟨f,maxi⟩ := Finite.exists_max (fun f => ν (M.submatrix id f).det)
  refine ⟨f, le_antisymm (up f) ?_⟩
  obtain ⟨R,op,e⟩ := h.retract'
  have : ν (M * R).det = 1 := by simp [e]
  rw [←this, det_mul_expand_cols]
  refine OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.sum_le _ (ν.nonneg _) (fun x _ => ?_)
  rw [map_mul,map_prod]
  exact (mul_le_of_le_one_right (ν.nonneg _) <|
    Finset.prod_le_one₀ (fun _ _ => ν.nonneg _) (fun _ _ => op.2 ..)).trans (maxi x)

public theorem minor {M : Matrix X Y ℂ} (h : Surj M) :
    IsGreatest (Set.range fun f => ν (M.submatrix id f).det) (Real.exp (depthₚ M)) := by
  let s := ValuedSVD.choose M h
  have factor f :
      ν (M.submatrix id f).det =
      Real.exp (depthₚ M) * ν (s.right.submatrix id f).det := by
    conv_lhs => rw [s.eq_mul]
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id, det_mul, det_mul,
      map_mul, map_mul, s.left_mul.det, ν_det_keys, one_mul, s.depth_eq]
  obtain ⟨⟨f,hf⟩,b⟩ := qual s.right_mul
  refine ⟨⟨f, by dsimp only at hf ⊢; rw [factor, hf, mul_one]⟩, Set.forall_mem_range.mpr fun g => ?_⟩
  rw [factor]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (b ⟨g,rfl⟩)

end CentroidCosts
end OAI.NumberTheory.Transcendence.PeriodBounds
