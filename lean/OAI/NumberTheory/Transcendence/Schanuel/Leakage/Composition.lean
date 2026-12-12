module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Submean
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.BlockGates

/-!
# Composing leaky gates

Use a commutator. Isometric costs are subadditive when evaluated at the
same state. Paste four states; elementary jumps between two slots cost
the original leakage up to a constant factor for the extra slots.

Also: change-of-chart equivariance, transfer between states after attenuation,
and assembly.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

variable (P : RowMaps E.cold)

private lemma bundle (f g : A ⇝ B) :
    ∃ d : double w ◇ A ⇝ double w ◇ B,
      ∀ i, d.mat i = rowBlockDiagonal ![f.mat i, g.mat i] :=
  ⟨door₂ f g, mat_door₂ f g⟩

/-! ## Equivariance -/

private lemma as_blocks {m n : Type} (a b : Matrix m n ℂ) :
    rowBlockDiagonal ![a, b] = blocks a 0 0 b := by
  ext ⟨j, x⟩ ⟨k, y⟩
  fin_cases j <;> fin_cases k <;>
    simp [rowBlockDiagonal_apply, blocks_00, blocks_01, blocks_10, blocks_11]

lemma equiv {A B : ThermalReg w} (s t : A ⇝ B) (x y : E A)
    {f : PostMat A} {g : PostMat B} (hf : Moderate w f) (hg : Moderate w g)
    (h : ∀ᶠ i in w.U, t.mat i * f i = g i * s.mat i) :
    P.leak (run s x) (run t y) g = P.leak x y f := by
  obtain ⟨d, hd⟩ := bundle s t
  rw [RowMaps.leak, ← P.run_block_paste x y s t d (.of_forall hd),
    RowMaps.leak, ← dist_run d (P.paste x y), ← run_seq, ← run_seq]
  apply congrArg _; apply E.run_congr
  apply h.mono
  intro i hi
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, matrix B hg, matrix A hf, hd, as_blocks]
  simp [lower, blocks_mul, hi]

lemma post {A : ThermalReg w} (t : A ⇝ A) (x y : E A)
    (ht : Moderate w t.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x (run t y) (fun i => t.mat i * f i) = P.leak x y f := by
  have h := equiv P idG t x y hf (ht.mmul hf) (.of_forall fun i => by
    rw [MatrixIso.mat_idG, Matrix.mul_one])
  rw [run_id] at h
  exact h

lemma pre {A : ThermalReg w} (s : A ⇝ A) (x y : E A)
    (hs : Moderate w s.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (fun i => f i * s.mat i) = P.leak (run s x) y f := by
  have h := equiv P s idG x y (hf.mmul hs) hf (.of_forall fun i => by
    rw [MatrixIso.mat_idG, Matrix.one_mul])
  rw [run_id] at h
  exact h.symm

lemma door [TightFix E] {A : ThermalReg w} (t : A ⇝ A) (x y : E A)
    (ht : Moderate w t.mat) :
    P.leak x y t.mat ≤ 2 * dist (run t x) y := by
  have h := pre P t x y ht (moderate_one w (N := A))
  simp only [Matrix.one_mul] at h
  rw [h]
  apply (lip P _ _ y y _).trans
  rw [one, dist_self, max_eq_left dist_nonneg, zero_add]

lemma par' {A B : ThermalReg w} (z : E B) (x y : E A) {f : PostMat A} (hf : Moderate w f) :
    P.leak (z ⊠ x) (z ⊠ y) (fun i => (1 : Matrix (B i) (B i) ℂ) ⊗ₖ f i) =
      P.leak x y f := by
  rw [← run_swap x z, ← run_swap y z]
  refine Eq.trans ?_ (par P x y z hf)
  exact equiv P swapG swapG _ _
    (hf.kronecker (moderate_one w (N := B)))
    ((moderate_one w (N := B)).kronecker hf)
    (.of_forall fun i => by
      rw [MatrixIso.mat_swapG, Equiv.pmat_mul, Equiv.mul_pmat]
      ext ⟨b, a⟩ ⟨a', b'⟩
      exact mul_comm _ _)

/-! ## Four slots -/

abbrev Slot := Fin 2 × Fin 2
abbrev quad (w : ThermalScale ι) := double w ◇ double w

def board (x : Slot → E A) : E (quad w ◇ A) :=
  P.paint (fun _ a => a) x

def splitGate (A : ThermalReg w) (e : Equiv.Perm Slot) :
    quad w ◇ A ⇝ double w ◇ (double w ◇ A) :=
  MatrixIso.perm (fun _ => e) ⨷ idG ⨟ assocG

lemma run_splitGate (e : Equiv.Perm Slot) (x : Slot → E A) :
    run (splitGate A e) (board P x) =
      P.paste (P.paste (x (e.symm (0,0))) (x (e.symm (0,1))))
              (P.paste (x (e.symm (1,0))) (x (e.symm (1,1)))) := by
  let p (i : ι) : double w i → Fin 2 := fun k => k
  have h := P.paint_paint (M := double w) (N := double w) p p
    (fun j k => x (e.symm (j,k)))
  dsimp only [p] at h
  rw [P.paint_two, P.paint_two, P.paint_two] at h
  rw [h, board, splitGate, run_seq, P.run_perm_paint]
  apply congrArg _
  exact (P.paint_comp (M := quad w) (fun _ a => a) e.symm x).symm

def splitIx (n : Type) (e : Equiv.Perm Slot) :=
  (e.prodCongr (.refl n)).trans (Equiv.prodAssoc _ _ _)

lemma mat_splitGate (A : ThermalReg w) (e : Equiv.Perm Slot) (i : ι) :
    (splitGate A e).mat i = (splitIx (A i) e).pmat ℂ := by
  simp [splitGate, splitIx, Equiv.pmat_trans, Equiv.pmat_prodCongr]

section Matrix

variable {n : Type} [DecidableEq n]

def jump (a b : Slot) (f : Matrix n n ℂ) : Matrix (Slot × n) (Slot × n) ℂ :=
  1 + single b a (1 : ℂ) ⊗ₖ f

lemma route [Fintype n] (e : Equiv.Perm Slot) (f : Matrix n n ℂ) :
    rowBlockDiagonal ![lower f, 1] * (splitIx n e).pmat ℂ =
    (splitIx n e).pmat ℂ * jump (e.symm (0,0)) (e.symm (0,1)) f := by
  rw [Equiv.mul_pmat, Equiv.pmat_mul]
  ext u v
  obtain ⟨v, rfl⟩ := (splitIx n e).symm.surjective v
  rw [submatrix_apply, Equiv.apply_symm_apply, submatrix_apply, id_eq, id_eq]
  simp only [jump, Matrix.add_apply, one_apply, (splitIx n e).symm.injective.eq_iff]
  rcases u with ⟨j, r, x⟩
  rcases v with ⟨k, s, y⟩
  fin_cases j <;> fin_cases k <;>
    simp [rowBlockDiagonal_apply, splitIx, lower_single, single_apply, one_apply]

lemma relation [Fintype n] (a b c : Slot) (hbc : b ≠ c)
    (hac : a ≠ c) (f g : Matrix n n ℂ) :
    jump b c g * jump a b f =
    jump a b f * jump b c g * jump a c (g * f) := by
  simp [jump, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hac,
    single_mul_single_of_ne _ _ _ _ hbc]
  abel

end Matrix

lemma slots {a b : Slot} (hab : a ≠ b) :
    ∃ e : Equiv.Perm Slot, e.symm (0,0) = a ∧ e.symm (0,1) = b := by
  let s := Equiv.swap (0,0) a
  have h : s (0,0) = a := Equiv.swap_apply_left ..
  have h' : a ≠ s (0,1) := h ▸ s.injective.ne (by decide : ((0,0):Slot) ≠ (0,1))
  refine ⟨(s.trans (Equiv.swap (s (0,1)) b)).symm, ?_, Equiv.swap_apply_left ..⟩
  rw [Equiv.symm_symm, Equiv.trans_apply, h, Equiv.swap_apply_of_ne_of_ne h' hab]

lemma jumping (x : Slot → E A) {a b : Slot} (hab : a ≠ b) {f : PostMat A}
    (hf : Moderate w f) :
    ∃ g : quad w ◇ A ⇝ quad w ◇ A, (∀ i, g.mat i = jump a b (f i)) ∧
      cost g (board P x) * Real.sqrt 2 = P.leak (x a) (x b) f := by
  obtain ⟨e, rfl, rfl⟩ := slots hab
  obtain ⟨d, hd⟩ := bundle (shear A f) idG
  let s := splitGate A e
  refine ⟨(s ⨟ d) ⨟ invG s, ?_, ?_⟩
  · intro i
    unfold s
    rw [MatrixIso.mat_seq, MatrixIso.mat_invG, MatrixIso.mat_seq, hd, MatrixIso.mat_idG, matrix A hf,
      mat_splitGate, route, ← mat_splitGate, ← Matrix.mul_assoc, MatrixIso.backward,
      Matrix.one_mul]
  · rw [cost, ← dist_run s, run_seq, run_inv', run_seq, run_splitGate,
      P.run_block_paste _ _ _ _ d (.of_forall hd), run_id]
    apply (sq_eq_sq₀ (by positivity) (nonneg P _ _ _)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), P.dist_paste_sq, dist_self, RowMaps.leak]
    ring

-- Commute and compare the cost of two paths (no cost for feedback).
lemma commute (f g h : A ⇝ A) (he : f ⨟ g = h ⨟ (g ⨟ f)) (x : E A) :
    cost h x ≤ 2 * (cost f x + cost g x) := by
  have eq : h = (f ⨟ g) ⨟ invG (g ⨟ f) := by
    rw [he]
    apply MatrixIso.ext; funext i
    rw [MatrixIso.mat_seq, MatrixIso.mat_seq h, MatrixIso.mat_invG, ← Matrix.mul_assoc, MatrixIso.backward,
      Matrix.one_mul]
  rw [eq]
  apply (cost_seq ..).trans
  rw [cost_inv]
  exact (add_le_add (cost_seq ..) (cost_seq ..)).trans_eq (by ring)

lemma mul {A : ThermalReg w} (x y z : E A) {g f : PostMat A} (hg : Moderate w g) (hf : Moderate w f) :
    P.leak x z (fun i => g i * f i) ≤ 2 * (P.leak x y f + P.leak y z g) := by
  let a : Slot := (0,0)
  let b : Slot := (0,1)
  let c : Slot := (1,0)
  have hab : a ≠ b := by decide +revert
  have hbc : b ≠ c := by decide +revert
  have hac : a ≠ c := by decide +revert
  let X : Slot → E A := fun t => !![x, y; z, x] t.1 t.2
  obtain ⟨F, mF, hF⟩ := jumping P X hab hf
  obtain ⟨G, mG, hG⟩ := jumping P X hbc hg
  obtain ⟨H, mH, hH⟩ := jumping P X hac (hg.mmul hf)
  have he : F ⨟ G = H ⨟ (G ⨟ F) := by
    apply MatrixIso.ext; funext i
    rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_seq, mF, mG, mH]
    exact relation _ _ _ hbc hac _ _
  change P.leak (X a) (X c) (fun i => g i * f i) ≤
    2 * (P.leak (X a) (X b) f + P.leak (X b) (X c) g)
  rw [← hH, ← hF, ← hG, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (commute F G H he _) (by positivity)

lemma slide {fee : ∀ {A : ThermalReg w}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) {A : ThermalReg w} (x y x' y' : E A) {t : ℝ} (ht : 0 ≤ t)
    {d : ℝ} (hx : fee x x' t ≤ d) (hy : fee y' y t ≤ d)
    {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (Leakage.scale w (-(2*t)) f) ≤ 4 * P.leak x' y' f + 12 * d := by
  let lag : PostMat A := Leakage.scale w (-t) (fun _ => 1)
  have hm : Moderate w lag := (moderate_one w).scale _
  have he : Leakage.scale w (-(2*t)) f = fun i => lag i * (f i * lag i) := by
    rw [show -(2*t) = -t + -t by ring, ← scale_scale]
    funext i
    unfold lag scale
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [he]
  apply (mul P x y' y hm (hf.mmul hm)).trans
  have h1 : P.leak x x' lag ≤ 2 * d :=
    (Derive.fee P tail x x' ht).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have h2 : P.leak y' y lag ≤ 2 * d :=
    (Derive.fee P tail y' y ht).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  linarith only [h1, h2, mul P x x' y' hf hm]

lemma postLaw : PostLaw P := fun t x y ht _ hf => post P t x y ht hf

lemma all : P.Laws where
  nonneg := nonneg P
  lip := lip P
  chord := chord_leak P
  congr := congr P
  zero := zero P
  neg := neg P
  add := add P
  mul := mul P
  scale := scale_leak P
  equiv := equiv P
  post := post P
  pre := pre P
  par := par P
  par' := par' P
  cold := cold P
  mode := mode P
  one := one P
  door := door P
  unitary := unitary P (postLaw P)
  fee tail _ x y := fee P tail x y
  slide := slide P
  major := major P
  maximum := maximum P
  diag := diag P (postLaw P)

end Derive

public theorem ShearLaws.of_estimates : ShearLaws where
  law := Derive.all
  shearMat := Derive.matrix

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
