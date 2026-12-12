module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Presentation
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.PivotValidity

/-!
# Static reduction and gluing

For `Pane`.
-/

public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot

open OAI.NumberTheory.Transcendence.Schanuel Presentation PeriodBounds TensorArrays Tensor Matrix
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {k : ScalarPivot}

section Kit

variable {R : Type} [CommRing R] {p : k.C → Matrix X X R}

omit [Fintype X] in
lemma allows_one : k.Allows (1 : k.C → Matrix X X R) := fun _ => Or.inl rfl

omit [Fintype X] in
lemma Allows.anchor (h : k.Allows p) : p k.anchor = 1 :=
  (h k.anchor).resolve_right fun q => q.1 rfl

omit [Fintype X] in
lemma Valid.clean (h : k.Valid) (a : k.Allows p) (b) (i j : k.Row b) :
    k.clean p b i (k.mark b j) = if i = j then 1 else 0 := by
  cases b with
  | false =>
    change k.eqn i (k.pivot j) • 1 = _
    rw [h.eqn_pivot]
    split <;> simp_all
  | true =>
    cases i <;> cases j <;>
      simp [ScalarPivot.clean, skin, mark, h.eqn_pivot, h.out_anchor, h.out_pivot,
        a.anchor, ite_smul]
    split
    next h => exact (ite_eq_left (congrArg some h)).symm
    next h => exact (ite_eq_right (mt Option.some.inj h)).symm

lemma Valid.kit (h : k.Valid) (a : k.Allows p) (g : k.C → GL X R) : k.Kit p g :=
  ⟨h, a, fun b i j => by
    rw [block, h.clean a]
    split
    · subst j
      rw [mul_one, Units.inv_mul]
    · rw [mul_zero, zero_mul]⟩

end Kit

variable {p : k.C → Matrix X X ℂ}

lemma det_oar (k : ScalarPivot) (b) : (k.oar b).det = 1 := by
  cases b with
  | false => exact det_one
  | true =>
    rw [oar, sub_eq_add_neg, ← neg_vecMulVec, vecMulVec_eq Unit,
      det_one_add_replicateCol_mul_replicateRow]
    simp

lemma det_reach (k : ScalarPivot) (g : k.C → GL X ℂ) (b) :
    (k.reach g b).det = ∏ i, ((g (k.mark b i)).val.det)⁻¹ := by
  -- determinant of OAI.Analysis.MatrixNorm.rowBlockDiagonal as e.g. in PumpProof
  rw [reach, det_mul, det_kronecker, det_oar, det_one, one_pow, one_pow, mul_one, mul_one,
    OAI.Analysis.MatrixNorm.rowBlockDiagonal, det_reindex_self, det_blockDiagonal]
  apply Finset.prod_congr rfl
  intro i _
  exact eq_inv_of_mul_eq_one_left (by rw [← det_mul, Units.inv_mul, det_one])

private lemma oar_rows (col : k.C → Matrix X X ℂ) (b) (i : k.Row b) (x) (c : Σ _ : k.C, X) :
    ((k.oar b ⊗ₖ (1 : Matrix X X ℂ)) * k.rows p col b) (i,x) c =
      (k.clean p b i c.1 * col c.1) x c.2 := by
  cases b with
  | false =>
    rw [oar, one_kronecker_one, Matrix.one_mul]
    rfl
  | true =>
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [oar, Matrix.sub_apply, vecMulVec_apply, Pi.single_apply, Matrix.one_apply,
      sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases i with
    | none => rw [Option.elim_none, zero_mul, sub_zero]; rfl
    | some q =>
      simp only [Option.elim_some, rows, of_apply, clean, Matrix.sub_mul,
        smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply]
      rw [zsmul_eq_mul]

lemma change_holds (k : ScalarPivot) (p : k.C → Matrix X X ℂ) (g : k.C → GL X ℂ) (b) :
    k.Change p g b where
  det := k.det_reach g b
  apply w := by
    rintro ⟨i,x⟩ c
    rw [reach, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, oar_rows, ite_mul, zero_mul,
      ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Matrix.mul_apply, mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc]
    rfl

lemma Kit.minor {g : k.C → GL X ℂ} (h : k.Kit p g) (b) :
    k.reach g b * (k.rows p (fun c => (g c).val) b).submatrix id
        (fun z : k.Row b × X => ⟨k.mark b z.1, z.2⟩) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  -- submatrix on columns does not affect the multiplication
  change (k.reach g b * k.rows p (fun c => (g c).val) b) (i,x) ⟨k.mark b j, y⟩ = _
  have e := (k.change_holds p g b).apply (fun _ => 1) (i,x) ⟨k.mark b j, y⟩
  simp only [one_smul, one_mul, h.pivoted] at e
  rw [e]
  by_cases e : i = j <;> simp [e, Matrix.one_apply]

lemma Valid.minor (h : k.Valid) (a : k.Allows p) (b) :
    (k.oar b ⊗ₖ (1 : Matrix X X ℂ)) * (k.rows p 1 b).submatrix id
        (fun z : k.Row b × X => ⟨k.mark b z.1, z.2⟩) = 1 := by
  have e := (h.kit a 1).minor b
  rw [reach] at e
  simp only [Pi.one_apply, inv_one, Units.val_one, OAI.Analysis.MatrixNorm.rowBlockDiagonal_one, Matrix.one_mul] at e
  exact e

lemma Valid.independent (h : k.Valid) (a : k.Allows p)
    {col : k.C → Matrix X X ℂ} (hc : ∀ c, IsUnit (col c)) : k.FullRank p col := by
  let g c := (hc c).unit
  let z (i : k.Row true × X) : (Σ _ : k.C, X) := ⟨k.mark true i.1, i.2⟩
  have r : k.rows p col true * ((1 : Matrix (Σ _ : k.C, X) _ ℂ).submatrix
      (Equiv.refl _) z * k.reach g true) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_submatrix_one]
    exact mul_eq_one_comm.mp ((h.kit a g).minor true)
  -- Cf Presentation.Surj.of_right
  intro v
  exact ⟨_ *ᵥ v, by rw [mulVec_mulVec, r, one_mulVec]⟩

lemma allAt_dabs [Nonempty X] (k : ScalarPivot) (L : Layout ℝ X) :
    (k.dabs L).AllAt (modem L).sites := by
  refine ⟨⟨_, (modem L).zero_mem_sites⟩, ?_, ?_⟩
  -- adapt Stamp.exists_allAt
  · intro z hz
    rcases Tensor.Layout.supp_prod _ _ hz with h|h
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (Tensor.Layout.supp_pi _ h)
      have : z = (t : ℝ) := Tensor.Layout.supp_atom _ _ ht
      exact this ▸ t.2
    · exact (PortLayout.mem_sites ..).mpr (.inr h)
  · intro z hz i j u v a
    exact a.1 ⟨z,hz⟩ rfl

lemma Valid.setUp [Nonempty X] (h : k.Valid) (a : k.Allows p) : k.SetUp p :=
  ⟨h, a, k.allAt_dabs, k.det_oar, h.minor a, h.independent a,
    h.kit a, k.change_holds p⟩

/-! ### Solutions -/

noncomputable section

def signals {C : Type} (col : C → Matrix X X ℂ) (v : (Σ _ : C, X) → ℂ) (c : C) : X → ℂ :=
  col c *ᵥ (fun x => v ⟨c,x⟩)

variable {A : Type} [AddCommGroup A]

def scan (k : ScalarPivot) (u : k.C → A) (q : k.Q) : A :=
  ∑ c, k.eqn q c • u c

def signal (k : ScalarPivot) (u : k.C → A) : A :=
  ∑ c, k.out c • u c

private lemma rows_mulVec (col : k.C → Matrix X X ℂ) (v) (b i x) :
    (k.rows p col b *ᵥ v) (i,x) =
      (∑ c, k.skin p b i c *ᵥ signals col v c) x := by
  rw [Finset.sum_apply]
  unfold signals
  simp only [mulVec_mulVec]
  exact Fintype.sum_sigma _

lemma sol_iff (col : k.C → Matrix X X ℂ) (v z) :
    k.Sol p col v z ↔
      k.scan (signals col v) = 0 ∧ k.signal (fun c => p c *ᵥ signals col v c) = z := by
  rw [Sol]
  simp only [funext_iff, Prod.forall, rows_mulVec, skin, smul_mulVec, one_mulVec, scan, signal,
    Pi.zero_apply]
  rfl

lemma sol_one_iff (col : k.C → Matrix X X ℂ) (v z) :
    k.Sol 1 col v z ↔ k.scan (signals col v) = 0 ∧ k.signal (signals col v) = z := by
  simp only [sol_iff, Pi.one_apply, one_mulVec]

lemma single_sol (col : Unit → Matrix X X ℂ) (v z) :
    single.Sol 1 col v z ↔ col () *ᵥ (fun x => v ⟨(), x⟩) = z := by
  rw [sol_one_iff, and_iff_right (funext fun q => Empty.elim q)]
  simp [signal, single, signals]

variable (x y : ScalarPivot) (u : x.C ⊕ y.C → A)

lemma join_scan :
    (x.join y).scan u = Sum.elim (x.scan (u ∘ Sum.inl)) (y.scan (u ∘ Sum.inr)) := by
  funext q
  cases q <;> simp [scan, join, Fintype.sum_sum_type]

lemma join_scan_zero :
    (x.join y).scan u = 0 ↔ x.scan (u ∘ Sum.inl) = 0 ∧ y.scan (u ∘ Sum.inr) = 0 := by
  rw [join_scan]
  change (Sum.elim _ _ : x.Q ⊕ y.Q → A) = 0 ↔ _
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

lemma join_signal :
    (x.join y).signal u = x.signal (u ∘ Sum.inl) + y.signal (u ∘ Sum.inr) := by
  simp [signal, join, Fintype.sum_sum_type]

omit [DecidableEq X] in
lemma mulVec_signal (M : Matrix X X ℂ) (a : x.C → X → ℂ) :
    M *ᵥ x.signal a = x.signal (fun c => M *ᵥ a c) := by
  simp only [signal, mulVec_sum, mulVec_smul]

lemma join_sol (M : Matrix X X ℂ) (post col col' v z) :
    (x.join y).Sol (Sum.elim (fun _ => M) post) (Sum.elim col col') v z ↔
      ∃ a b, x.Sol 1 col (v ∘ leftVar) a ∧
             y.Sol post col' (v ∘ rightVar) b ∧ M *ᵥ a + b = z := by
  rw [sol_iff, join_scan_zero, join_signal]
  simp only [sol_iff, Pi.one_apply, one_mulVec]
  constructor
  · rintro ⟨⟨hx, hy⟩, e⟩
    refine ⟨_, _, ⟨hx, rfl⟩, ⟨hy, rfl⟩, ?_⟩
    rw [mulVec_signal]
    exact e
  · rintro ⟨_, _, ⟨hx, rfl⟩, ⟨hy, rfl⟩, e⟩
    rw [mulVec_signal] at e
    exact ⟨⟨hx, hy⟩, e⟩

lemma meet_scan_none :
    (x.meet y).scan u none = x.signal (u ∘ Sum.inl) - y.signal (u ∘ Sum.inr) := by
  simp [scan, signal, meet, Fintype.sum_sum_type, sub_eq_add_neg]

lemma meet_scan_some (q) :
    (x.meet y).scan u (some q) = (x.join y).scan u q -
      (x.join y).eqn q (.inl x.anchor) • (x.meet y).scan u none := by
  simp only [scan, meet_eqn_some, Finset.smul_sum, sub_smul, mul_smul, Finset.sum_sub_distrib]
  rfl

lemma meet_signal :
    (x.meet y).signal u = y.signal (u ∘ Sum.inr) := by
  simp [signal, meet, Fintype.sum_sum_type]

lemma meet_scan_zero :
    (x.meet y).scan u = 0 ↔
      (x.join y).scan u = 0 ∧ x.signal (u ∘ Sum.inl) = y.signal (u ∘ Sum.inr) := by
  rw [← sub_eq_zero (a := x.signal _), ← meet_scan_none]
  constructor
  · intro e
    refine ⟨funext fun q => ?_, congrFun e none⟩
    have h := meet_scan_some x y u q
    rw [e, Pi.zero_apply, Pi.zero_apply, smul_zero, sub_zero] at h
    exact h.symm
  · rintro ⟨h, e⟩
    funext q
    cases q
    · exact e
    · rw [meet_scan_some, e, smul_zero, sub_zero, h]
      rfl

lemma meet_sol (col : x.C → Matrix X X ℂ) (col' v z) :
    (x.meet y).Sol 1 (Sum.elim col col') v z ↔
      x.Sol 1 col (v ∘ leftVar) z ∧ y.Sol 1 col' (v ∘ rightVar) z := by
  rw [sol_one_iff, meet_scan_zero, join_scan_zero, meet_signal, sol_one_iff, sol_one_iff]
  exact ⟨fun ⟨⟨⟨hx,hy⟩,e⟩,hz⟩ => ⟨⟨hx,e.trans hz⟩,hy,hz⟩,
    fun ⟨⟨hx,s⟩,hy,t⟩ => ⟨⟨⟨hx,hy⟩,s.trans t.symm⟩,t⟩⟩

theorem rudder [Nonempty X] : Rudder X :=
  ⟨Valid.setUp, single_sol, join_sol, meet_sol⟩

end

end OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot
