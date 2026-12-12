module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Align
public import OAI.NumberTheory.Transcendence.Groups.RSys.Match
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# Tensors and morphisms in de Rham coordinates

For a Tate-triangular matrix use the rational lattice (`bet`: a ℚ-structure)
on its row-indexed coordinate vector space spanned by its columns.
Morphisms in de Rham coordinates are homogeneous maps preserving this.

`IsCorrespondence`: tensor-closed relation on such matrices
(closed under simultaneous subobjects and quotients).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix
open Groups Matrix Function
open scoped Kronecker

variable {n m u v : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v]
variable (p : TMatrix n) (q : TMatrix m)

lemma tens_P : (p.tens q).P = glTens (p.P, q.P) := rfl

lemma grade_tens (x : ℂˣ) :
    gradeUnit (p.tens q).deg x = glTens (gradeUnit p.deg x, gradeUnit q.deg x) := by
  exact Units.ext (tens_grade p q x)

lemma tens_toSys : (p.tens q).toSys = p.toSys.tens q.toSys := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, grade_tens, tens_P, ← map_inv, ← map_mul, ← map_mul]
  rfl

/-- Betti structure viewed in de Rham coordinates. -/
def bet : Submodule ℚ (n → ℂ) := Submodule.span ℚ (Set.range p.P.val.col)

lemma col_mem_bet (i) : p.P.val.col i ∈ p.bet :=
  Submodule.subset_span ⟨_, rfl⟩

lemma mem_bet_iff_sum (x : n → ℂ) :
    x ∈ p.bet ↔ ∃ c : n → ℚ, ∑ i, c i • p.P.val.col i = x :=
  Submodule.mem_span_range_iff_exists_fun ..

lemma mem_bet_iff_mulVec (x : n → ℂ) :
    x ∈ p.bet ↔ ∃ c : n → ℚ, p.P.val *ᵥ (fun i => (c i : ℂ)) = x := by
  rw [mem_bet_iff_sum]
  apply exists_congr
  intro c
  refine eq_iff_eq_cancel_right.mpr ?_
  ext
  simp [Finset.sum_apply, mulVec, dotProduct, Rat.smul_def, mul_comm]

lemma mem_bet_iff (x : n → ℂ) :
    x ∈ p.bet ↔ IsRationalPoint ℚ ((p.P⁻¹).val *ᵥ x) := by
  rw [mem_bet_iff_mulVec, isRationalPoint_pi_iff]
  simp only [isRationalPoint_iff, Set.mem_range, eq_ratCast]
  constructor
  · rintro ⟨c, rfl⟩ i
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    rw [funext hc, mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma mem_sum_bet (x : n ⊕ m → ℂ) :
    x ∈ (p.sum q).bet ↔ x ∘ Sum.inl ∈ p.bet ∧ x ∘ Sum.inr ∈ q.bet := by
  simp only [mem_bet_iff, sum_P, ← map_inv, glSum_val, fromBlocks_mulVec,
    zero_mulVec, add_zero, zero_add, isRationalPoint_pi_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  rfl

lemma mem_twist_bet (a : ℤ) (x : n → ℂ) :
    x ∈ (p.twist a).bet ↔ (tatePeriod ^ a)⁻¹ • x ∈ p.bet := by
  rw [mem_bet_iff, mem_bet_iff, twist_val_inv, smul_mulVec, mulVec_smul]

lemma tens_col (i : n × m) :
    (p.tens q).P.val.col i = vecTensor (p.P.val.col i.1) (q.P.val.col i.2) := rfl

variable {p q}

lemma mem_tens_bet {x : n → ℂ} {y : m → ℂ}
    (hx : x ∈ p.bet) (hy : y ∈ q.bet) :
    vecTensor x y ∈ (p.tens q).bet := by
  simp only [mem_bet_iff, tens_P, ← map_inv, glTens_val, kronecker_mulVec_vecTensor,
    isRationalPoint_pi_iff] at *
  exact fun _ => (hx _).mul (hy _)

/-- Morphism in de Rham coordinates. -/
structure DHom (p : TMatrix n) (q : TMatrix m) (f : Matrix m n ℂ) : Prop where
  deg : ShiftHomog q.deg p.deg 0 f
  mem : ∀ {x}, x ∈ p.bet → f *ᵥ x ∈ q.bet

variable {f : Matrix m n ℂ}

lemma DHom.of_col (hd : ShiftHomog q.deg p.deg 0 f)
    (h : ∀ i, f *ᵥ p.P.val.col i ∈ q.bet) : p.DHom q f := by
  refine ⟨hd, fun {x} hx => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_bet_iff_sum ..).mp hx
  rw [mulVec_sum]
  exact q.bet.sum_mem (fun i _ => by rw [mulVec_smul]; exact q.bet.smul_mem _ (h i))

lemma dhom_dR_iff :
    p.DHom q (p.dR q f) ↔ p.toSys.IsHom q.toSys f := by
  have h (j : n) : p.dR q f *ᵥ p.P.val.col j ∈ q.bet ↔
      ∀ i, IsRationalPoint ℚ (f i j) := by
    rw [mem_bet_iff, ← mulVec_single_one]
    rw [mulVec_mulVec, mulVec_mulVec, of_dR, mulVec_single_one]
    rw [isRationalPoint_pi_iff]
    rfl
  rw [isHom_iff, isRationalPoint_matrix_iff, forall_comm]
  exact ⟨fun hf => ⟨fun j => (h j).mp (hf.mem (p.col_mem_bet j)), hf.deg⟩,
    fun hf => .of_col hf.2 (fun j => (h j).mpr (hf.1 j))⟩

/-- Translate map back to Betti coordinates. -/
def toBet (p : TMatrix n) (q : TMatrix m) (f : Matrix m n ℂ) : Matrix m n ℂ :=
  (q.P⁻¹).val * f * p.P.val

lemma dR_toBet (p : TMatrix n) (q : TMatrix m) (f : Matrix m n ℂ) :
    p.dR q (p.toBet q f) = f := by
  rw [dR_eq_iff, toBet, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

lemma dR_toBet' (p : TMatrix n) (q : TMatrix m) (f : Matrix m n ℂ) :
    p.toSys.dR q.toSys (p.toBet q f) = f := dR_toBet ..

lemma minj_toBet : Injective (p.toBet q f).mulVec ↔ Injective f.mulVec := by
  rw [← p.toSys.minj_dR q.toSys]
  rw [dR_toBet']

lemma msurj_toBet : Surjective (p.toBet q f).mulVec ↔ Surjective f.mulVec := by
  rw [← p.toSys.msurj_dR q.toSys]
  rw [dR_toBet']

lemma dhom_iff : p.DHom q f ↔ p.toSys.IsHom q.toSys (p.toBet q f) := by
  rw [← dhom_dR_iff, dR_toBet]

namespace DHom

lemma isHom (h : p.DHom q f) : p.toSys.IsHom q.toSys (p.toBet q f) := dhom_iff.mp h

lemma rational (h : p.DHom q f) : IsRationalPoint ℚ f :=
  dR_toBet p q f ▸ rat_dR_of_isHom h.isHom

lemma one {q : TMatrix n} (hd : p.deg = q.deg) (hb : p.bet ≤ q.bet) :
    p.DHom q 1 where
  deg := by rw [hd]; exact .one
  mem := by intro x hx; rw [one_mulVec]; exact hb hx

lemma id (p : TMatrix n) : p.DHom p 1 := .one rfl le_rfl

lemma comp {r : TMatrix u} {g : Matrix u m ℂ}
    (hg : q.DHom r g) (hf : p.DHom q f) :
    p.DHom r (g * f) where
  deg := hg.deg.mul_zero hf.deg
  mem := by intro x hx; rw [← mulVec_mulVec]; exact hg.mem (hf.mem hx)

lemma rows {r : TMatrix u} {g : Matrix u n ℂ}
    (hf : p.DHom q f) (hg : p.DHom r g) :
    p.DHom (q.sum r) (fromRows f g) where
  deg := by
    rintro (i|i) j h
    · exact hf.deg h
    · exact hg.deg h
  mem := by
    intro x hx
    rw [fromRows_mulVec, mem_sum_bet]
    exact ⟨hf.mem hx, hg.mem hx⟩

lemma tens {r : TMatrix u} {s : TMatrix v} {g : Matrix v u ℂ}
    (hf : p.DHom q f) (hg : r.DHom s g) :
    (p.tens r).DHom (q.tens s) (f ⊗ₖ g) := by
  refine .of_col ?_ (fun i => ?_)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    rw [kroneckerMap_apply]
    simp only [tens_deg] at h
    by_cases h₁ : q.deg i - p.deg i' = 0
    · exact mul_eq_zero_of_right _ (hg.deg (show s.deg j - r.deg j' ≠ 0 by omega))
    · exact mul_eq_zero_of_left (hf.deg h₁) _
  · rw [tens_col, kronecker_mulVec_vecTensor]
    exact mem_tens_bet (hf.mem (p.col_mem_bet _)) (hg.mem (r.col_mem_bet _))

lemma twist (h : p.DHom q f) (k : ℤ) : (p.twist k).DHom (q.twist k) f where
  deg := by
    intro i j hij
    simp only [twist_deg] at hij
    exact h.deg (by omega)
  mem := by
    intro x hx
    rw [mem_twist_bet] at *
    rw [← mulVec_smul]
    exact h.mem hx

end DHom

abbrev PairPred :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a], TMatrix a → TMatrix a → Prop

structure IsCorrespondence (C : PairPred) : Prop where
  unit : C (tate 0) (tate 0)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃x x' : TMatrix a⦄ :
    C x x' → C x.dual x'.dual
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃x x' : TMatrix a⦄ ⦃y y' : TMatrix b⦄ :
    C x x' → C y y' → C (x.sum y) (x'.sum y')
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃x x' : TMatrix a⦄ ⦃y y' : TMatrix b⦄ :
    C x x' → C y y' → C (x.tens y) (x'.tens y')
  mono ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃x x' : TMatrix a⦄ ⦃y y' : TMatrix b⦄ ⦃g : Matrix b a ℂ⦄ :
    C y y' → x.DHom y g → x'.DHom y' g → Injective g.mulVec → C x x'
  epi ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃x x' : TMatrix a⦄ ⦃y y' : TMatrix b⦄ ⦃g : Matrix b a ℂ⦄ :
    C x x' → x.DHom y g → x'.DHom y' g → Surjective g.mulVec → C y y'

lemma correspondence_fst {P : RSys.Pred qbar HT} (h : P.TensorClosed) :
    IsCorrespondence (fun _ _ _ x _ => P x.toSys) where
  unit := by rw [tate_zero_toSys]; exact h.unit
  dual := by
    intros
    rw [dual_toSys]
    exact h.dual (by assumption)
  sum := by intros; rw [sum_toSys]; apply h.sum <;> assumption
  tens := by intros; rw [tens_toSys]; apply h.tens <;> assumption
  mono := fun _ _ _ _ _ _ _ _ _ _ _ hy hg _ hi => h.mono hy hg.isHom (minj_toBet.mpr hi)
  epi := fun _ _ _ _ _ _ _ _ _ _ _ hx hg _ hi => h.epi hx hg.isHom (msurj_toBet.mpr hi)

variable {p' : TMatrix n} {q' : TMatrix m}
variable {E : Type*} [IsEmpty E]

lemma DHom.matched (hf : p.DHom q f) (hf' : p'.DHom q' f)
    {c : E → GL n ℂ} {c' : E → GL m ℂ} {σ : GalC} :
    RSys.MatchedHom σ p.toSys p'.toSys c q.toSys q'.toSys c' (p.toBet q f) (p'.toBet q' f) where
  fst := hf.isHom
  snd := hf'.isHom
  dR := by rw [dR_toBet', dR_toBet']; exact hf.rational _ (Fixes.rat _)
  comm e := isEmptyElim e

lemma correspondence_matches {P : RSys.MatchPred qbar HT qbar HT E}
    (h : P.TensorClosed) (σ : GalC) :
    IsCorrespondence (fun _ _ _ x y => RSys.Matches σ P x.toSys y.toSys 1) where
  unit := by rw [tate_zero_toSys]; exact .of h.unit
  dual := by
    intro _ _ _ _ _ hx
    rw [dual_toSys, dual_toSys]
    convert hx.dual h using 1
  sum := by
    intro _ _ _ _ _ _ _ _ _ _ hx hy
    rw [sum_toSys, sum_toSys]
    convert hx.sum hy h using 1
  tens := by
    intro _ _ _ _ _ _ _ _ _ _ hx hy
    rw [tens_toSys, tens_toSys]
    convert hx.tens hy h using 1
  mono := fun _ _ _ _ _ _ _ _ _ _ _ hy hg hg' hi =>
    hy.mono' (hg.matched hg') (minj_toBet.mpr hi)
  epi := fun _ _ _ _ _ _ _ _ _ _ _ hx hg hg' hi =>
    hx.epi' (hg.matched hg') (msurj_toBet.mpr hi)

section

lemma eq_tate (r : TMatrix Unit) (a : ℤ) (h : r.deg () = a) :
    r = tate a := by
  refine TMatrix.ext (funext fun _ => h) (Units.ext ?_)
  ext i j
  rw [r.triangular () () le_rfl, ite_eq_left rfl, h, tate_P_apply]

lemma dual_tate (a : ℤ) : (tate a).dual = tate (-a) := eq_tate _ _ rfl

/-- Include coordinates by extension by zero. -/
def insertMatrix (j : n ↪ m) : Matrix m n ℂ :=
  (1 : Matrix m m ℂ).submatrix id j

section
omit [Fintype m] [DecidableEq n]
lemma insertMatrix_apply (j : n ↪ m) (x : n → ℂ) (i : n) :
    (insertMatrix j *ᵥ x) (j i) = x i := by
  classical
  simp [insertMatrix, mulVec, dotProduct, Matrix.one_apply]

lemma insertMatrix_zero (j : n ↪ m) (x : n → ℂ) (i : m) (hi : i ∉ Set.range j) :
    (insertMatrix j *ᵥ x) i = 0 := by
  have h (k : n) : i ≠ j k := by rintro rfl; exact hi ⟨_, rfl⟩
  simp [insertMatrix, mulVec, dotProduct, h]

lemma insertMatrix_minj (j : n ↪ m) : Injective (insertMatrix j).mulVec :=
  fun _ _ h => funext fun i => by simpa [insertMatrix_apply] using congrFun h (j i)

end

lemma DHom.insert (j : n ↪ m) (hd : ∀ i, q.deg (j i) = p.deg i)
    (hp : ∀ i k, q.P (j i) (j k) = p.P i k)
    (hz : ∀ i ∉ Set.range j, ∀ k, q.P i (j k) = 0) :
    p.DHom q (insertMatrix j) := by
  refine .of_col ?_ (fun k => ?_)
  · intro i k hi
    have h : i ≠ j k := by rintro rfl; rw [hd] at hi; omega
    simp [insertMatrix, h]
  · suffices insertMatrix j *ᵥ p.P.val.col k = q.P.val.col (j k) by
      rw [this]; exact q.col_mem_bet _
    ext i
    by_cases h : i ∈ Set.range j
    · obtain ⟨i, rfl⟩ := h
      rw [insertMatrix_apply]
      exact (hp ..).symm
    · rw [insertMatrix_zero _ _ _ h]
      exact (hz i h _).symm

lemma DHom.max_line (a : ℤ) (j : Unit ↪ n)
    (hd : p.deg (j ()) = a) (ht : ∀ i, p.deg i ≤ a) :
    (tate a).DHom p (insertMatrix j) := by
  apply DHom.insert _ (fun _ => hd)
  · rintro ⟨⟩ ⟨⟩
    rw [p.triangular _ _ le_rfl, ite_eq_left rfl, hd, tate_P_apply]
  · intro i hi k
    rw [p.triangular i _ ((ht i).trans_eq hd.symm), ite_eq_right]
    rintro rfl; exact hi ⟨_, rfl⟩

lemma DHom.twist_tens (p : TMatrix n) (a : ℤ) :
    (p.twist a).DHom (p.tens (tate a))
      (insertMatrix ((Equiv.prodPUnit n).symm.toEmbedding)) := by
  apply DHom.insert _ (fun _ => rfl)
  · intro i k
    rw [tens_P, glTens_val, kroneckerMap_apply, tate_P_apply, twist_val]
    exact mul_comm ..
  · rintro ⟨i, ⟨⟩⟩ hi
    exact (hi ⟨i, rfl⟩).elim

end

namespace IsCorrespondence

variable {C : PairPred}

lemma twist (hc : IsCorrespondence C)
    (hp : C p p') {a : ℤ} (ha : C (tate a) (tate a)) :
    C (p.twist a) (p'.twist a) :=
  hc.mono (hc.tens hp ha) (DHom.twist_tens ..) (DHom.twist_tens ..) (insertMatrix_minj _)

lemma tate_max (hc : IsCorrespondence C)
    (hp : C p p') (hd : p.deg = p'.deg)
    (a : ℤ) (i : n) (hi : p.deg i = a) (hm : ∀ j, p.deg j ≤ a) :
    C (tate a) (tate a) := by
  let j : Unit ↪ n := ⟨fun _ => i, fun _ _ _ => rfl⟩
  apply hc.mono hp (DHom.max_line a j hi hm) _ (insertMatrix_minj _)
  exact DHom.max_line a j (by rw [← hd]; exact hi) (by rw [← hd]; exact hm)

lemma joint_mono (hc : IsCorrespondence C) {r r' : TMatrix u} {g : Matrix u n ℂ}
    (hq : C q q') (hr : C r r')
    (hf : p.DHom q f) (hf' : p'.DHom q' f)
    (hg : p.DHom r g) (hg' : p'.DHom r' g)
    (hi : ∀ x, f *ᵥ x = 0 → g *ᵥ x = 0 → x = 0) :
    C p p' := by
  apply hc.mono (hc.sum hq hr) (hf.rows hg) (hf'.rows hg')
  intro x y h
  rw [← sub_eq_zero, ← mulVec_sub, fromRows_mulVec] at h
  apply sub_eq_zero.mp
  exact hi _ (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))

end IsCorrespondence

/-! ## Changing frames of the same Betti structure -/

lemma finite_bet (p : TMatrix n) : FiniteDimensional ℚ p.bet :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

lemma finrank_bet (p : TMatrix n) : Module.finrank ℚ p.bet = Fintype.card n := by
  have h : LinearIndependent ℂ p.P.val.col := mulVec_injective_iff.mp (minj_gl _)
  exact finrank_span_eq_card (h.restrict_scalars (by intro a b; simp))

lemma bet_eq_of_le (h : p.bet ≤ p'.bet) : p.bet = p'.bet :=
  letI := p'.finite_bet
  Submodule.eq_of_le_of_finrank_eq h (by rw [finrank_bet, finrank_bet])

lemma bet_eq_of_col (h : ∀ i, p.P.val.col i ∈ p'.bet) : p.bet = p'.bet :=
  bet_eq_of_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))

lemma adjacent_diff (hd : p.deg = p'.deg) (hb : p.bet ≤ p'.bet)
    (i j : n) (hij : p.deg i - p.deg j = 1) :
    p.unip i j - p'.unip i j ∈ Set.range (algebraMap ℚ ℂ) := by
  let B := p.toBet p' 1
  have hB : TriDeg p'.deg 1 B := by
    have h := p.triangular
    rw [hd] at h
    unfold B toBet
    rw [Matrix.mul_one]
    simpa [tatePeriod_ne_zero] using p'.triangular_inv.mul h
  have hu : p'.unip * B = p.unip := by
    unfold B toBet unip
    rw [hd, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc p'.P.val, Units.mul_inv,
      Matrix.one_mul]
  have h2 := p'.triDeg_unip.sub_one.mul hB.sub_one
  have he := h2 (show p'.deg i - p'.deg j < 1 + 1 by rw [← hd, hij]; decide)
  rw [sub_mul, mul_sub, hu, mul_one, one_mul, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.one_apply, ite_eq_right (show i ≠ j by rintro rfl; omega),
    sub_zero, sub_eq_zero] at he
  rw [he]
  have hr : IsRationalPoint ℚ B := (DHom.one hd hb).isHom.1
  exact isRationalPoint_iff.mp ((isRationalPoint_matrix_iff.mp hr) i j)

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
