module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Diagonal
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic

/-!
# Shears as Doors and elementary laws

The shear of a moderate family has determinant one, but use something simpler
than treating general determinant-one gates. Tight shears are immediate.
Now conjugate by a two-level diagonal matrix. This has the advantage of giving the basic
`scale` effect too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

def boost (A : ThermalReg w) (r : ℝ) : double w ◇ A ⇝ double w ◇ A :=
  (binaryScale w r).gate ⨷ idG

private lemma boost_mat (A : ThermalReg w) (r : ℝ) (i : ι) :
    (boost A r).mat i =
      diagonal (fun j => (Real.exp ((binaryScale w r).score i j.1 / w.temp i) : ℂ)) := by
  ext ⟨j, x⟩ ⟨k, y⟩
  simp [boost, TwoLevel.gate_mat, diagonal_apply, one_apply, mul_ite,
    ← ite_and, and_comm]

lemma boost_lower (A : ThermalReg w) (r : ℝ) (f : PostMat A) (i : ι) :
    (boost A r).mat i * lower (f i) =
      lower (scale w r f i) * (boost A r).mat i := by
  rw [boost_mat, binaryScale_score]
  ext ⟨j, x⟩ ⟨k, y⟩
  change Fin 2 at j k
  rw [diagonal_mul, mul_diagonal]
  fin_cases j <;> fin_cases k <;>
    simp [lower, blocks_00, blocks_01, blocks_10, blocks_11, one_apply, mul_ite, ite_mul, -Complex.ofReal_exp]

  rw [mul_comm (scale w r f i x y), scale, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div,
    show -(r/2)+r = r/2 from by ring]

lemma lower_cost {f : PostMat A} (hf : Bound w f 0) :
    Bound w (fun i => lower (f i)) 0 := by
  simp only [lower_single]
  apply (bound_one w).add
  simpa only [zero_add] using (bound_const w (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ))).kronecker hf

def tightShear {f : PostMat A} (hf : Bound w f 0) : double w ◇ A ⇝ double w ◇ A where
  mat i := lower (f i)
  back i := lower (-f i)
  ok := .tight
    (fun _ => by rw [← lower_add, add_neg_cancel, lower_zero])
    (fun _ => by rw [← lower_add, neg_add_cancel, lower_zero])
    (lower_cost hf) (lower_cost hf.neg)

private lemma existsIso {f : PostMat A} (hf : Moderate w f) :
    ∃ g : double w ◇ A ⇝ double w ◇ A, ∀ i, g.mat i = lower (f i) := by
  obtain ⟨r, hf⟩ := hf
  have hb : Bound w (scale w (-r) f) 0 := by simpa using hf.scale (-r)
  refine ⟨(invG (boost A r)) ⨟ tightShear hb ⨟ boost A r, fun i => ?_⟩
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_invG]
  change _ * lower _ * _ = _
  rw [boost_lower, scale_scale, add_neg_cancel, scale_zero, Matrix.mul_assoc,
    MatrixIso.forward, Matrix.mul_one]

lemma matrix (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f) (i : ι) :
    (shear A f).mat i = lower (f i) := by
  rw [shear, dite_eq_left (And.intro hf (existsIso hf))]
  exact Classical.choose_spec (existsIso hf) i

lemma boost_shear (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    shear A f ⨟ boost A r = boost A r ⨟ shear A (scale w r f) := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, matrix A hf, matrix A (hf.scale r), boost_lower]

lemma mul_shear (A : ThermalReg w) {f g : PostMat A} (hf : Moderate w f)
    (hg : Moderate w g) :
    shear A g ⨟ shear A f = shear A (fun i => f i + g i) := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, matrix A hf, matrix A hg, matrix A (hf.add hg), lower_add]

lemma shear_zero (A : ThermalReg w) : shear A (fun _ => 0) = idG := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_idG, matrix A (moderate_zero w), lower_zero]

/-! ## Gate displacements -/

def cost (g : A ⇝ A) (x : E A) : ℝ := dist x (run g x)

lemma cost_conj (g : A ⇝ A) (h : B ⇝ B) (s : A ⇝ B)
    (hh : g ⨟ s = s ⨟ h) (x : E A) :
    cost h (run s x) = cost g x := by
  rw [cost, cost, ← run_seq, ← hh, run_seq, dist_run]

lemma cost_inv (g : A ⇝ A) (x : E A) :
    cost (invG g) x = cost g x := by
  rw [cost, ← dist_run g, run_inv', dist_comm]
  rfl

lemma cost_lip (g : A ⇝ A) (x y : E A) :
    cost g x ≤ cost g y + 2 * dist x y := by
  unfold cost
  calc
    _ ≤ dist x y + dist y (run g y) + dist (run g y) (run g x) :=
      dist_triangle4 ..
    _ = _ := by rw [dist_run, dist_comm y x]; ring

lemma cost_seq (g h : A ⇝ A) (x : E A) :
    cost (g ⨟ h) x ≤ cost h x + cost g x := by
  rw [cost, run_seq, cost, cost, ← dist_run h x (run g x)]
  exact dist_triangle ..

variable (P : RowMaps E.cold)

lemma cost_shear (x y : E A) (f : PostMat A) :
    cost (shear A f) (P.paste x y) = P.leak x y f := rfl

lemma nonneg (x y : E A) (f : PostMat A) :
    0 ≤ P.leak x y f := dist_nonneg

lemma lip (x y x' y' : E A) (f : PostMat A) :
    P.leak x y f ≤ P.leak x' y' f + 2 * max (dist x x') (dist y y') :=
  (cost_lip (shear A f) (P.paste x y) (P.paste x' y')).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.dist_paste_le ..) (by norm_num)))

lemma fallback (x y : E A) {f : PostMat A} (hf : ¬ Moderate w f) :
    P.leak x y f = 0 := by
  rw [RowMaps.leak, shear, dite_eq_right (mt And.left hf), run_id, dist_self]

lemma congr (x y : E A) {f g : PostMat A} (h : ∀ᶠ i in w.U, f i = g i) :
    P.leak x y f = P.leak x y g := by
  by_cases hf : Moderate w f
  · unfold RowMaps.leak
    apply congrArg _
    apply E.run_congr
    filter_upwards [h] with i hi
    rw [matrix A hf, matrix A (hf.congr h), hi]
  · rw [fallback P x y hf, fallback P x y (mt (fun hg => hg.congr (h.mono fun _ e => e.symm)) hf)]

lemma zero (x y : E A) :
    P.leak x y (fun _ => 0) = 0 := by
  rw [RowMaps.leak, shear_zero, run_id, dist_self]

lemma add (x y : E A) {f g : PostMat A} (hf : Moderate w f) (hg : Moderate w g) :
    P.leak x y (fun i => f i + g i) ≤ P.leak x y f + P.leak x y g := by
  rw [← cost_shear, ← mul_shear A hf hg]
  exact cost_seq ..

lemma neg (x y : E A) (f : PostMat A) :
    P.leak x y (fun i => -f i) = P.leak x y f := by
  by_cases hf : Moderate w f
  · rw [RowMaps.leak, ← dist_run (shear A f), ← run_seq,
      mul_shear A hf hf.neg]
    simp only [add_neg_cancel, shear_zero]
    rw [RowMaps.leak, dist_comm, run_id]
  · have hn : ¬ Moderate w (fun i => -f i) := fun h => hf (by simpa using h.neg)
    rw [fallback P x y hn, fallback P x y hf]

lemma paste_chord (x y x' y' : E A) (t : unitInterval) :
    P.paste (chord x x' t) (chord y y' t) = chord (P.paste x y) (P.paste x' y') t := by
  have ht : 0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.prop.2
  apply eq_chord
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.prop.1 dist_nonneg)
    rw [P.dist_paste_sq, mul_pow, P.dist_paste_sq, dist_chord_left, dist_chord_left]
    exact le_of_eq (by ring)
  · refine le_of_sq_le_sq ?_ (mul_nonneg ht dist_nonneg)
    rw [P.dist_paste_sq, mul_pow, P.dist_paste_sq, dist_chord_right, dist_chord_right]
    exact le_of_eq (by ring)

lemma chord_leak (x y x' y' : E A) (f : PostMat A) (t : unitInterval) :
    P.leak (CAT.chord x x' t) (CAT.chord y y' t) f ≤
      (1 - (t:ℝ)) * P.leak x y f + (t:ℝ) * P.leak x' y' f := by
  unfold RowMaps.leak
  rw [paste_chord, (isometry_run _).map_chord]
  exact dist_chord_le ..

lemma boost_cost (x y : E A) (r : ℝ) :
    cost (boost A r) (P.paste x y) ≤ |r| / 2 := by
  have hs : (cost (boost A r) (P.paste x y)) ^ 2 = r^2 * (1/2) * (1 - 1/2) := by
    let p (i : ι) : double w i → Fin 2 := id
    let s : Fin 2 → ℝ := ![-(r/2), r/2]
    have he : (binaryScale w r).score = fun i j => s (p i j) :=
      funext fun i => binaryScale_score w r i
    refine tendsto_nhds_unique (P.dist_dial_paint_sq p s (binaryScale w r).gate ?_ ![x,y]) ?_
    · rw [← he]
      exact .of_forall fun _ => rfl
    · have h := (binaryScale w r).variance
      rw [he] at h
      exact h
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs, div_pow, sq_abs]
  exact le_of_eq (by ring)

lemma scale_leak (x y : E A) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    P.leak x y (scale w r f) ≤ P.leak x y f + |r| := by
  rw [← cost_shear, ← cost_shear]
  apply (cost_lip _ _ (run (boost A r) (P.paste x y))).trans
  rw [cost_conj _ _ _ (boost_shear A hf r)]
  refine add_le_add le_rfl ?_
  change 2 * cost _ _ ≤ _
  linarith [boost_cost P x y r]

lemma par (x y : E A) (z : E B) {f : PostMat A} (hf : Moderate w f) :
    P.leak (x ⊠ z) (y ⊠ z) (fun i => f i ⊗ₖ (1 : Matrix (B i) (B i) ℂ)) =
      P.leak x y f := by
  rw [← cost_shear, P.paste_pack, cost_conj (shear A f ⨷ idG)]
  · rw [cost, run_par, run_id, dist_pack_right]
    rfl
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_assocG, MatrixIso.mat_par, MatrixIso.mat_idG,
      matrix A hf, matrix (A ◇ B) (hf.kronecker (moderate_one w (N := B))),
      Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨j, a, b⟩ ⟨⟨k, a'⟩, b'⟩
  change Fin 2 at j k
  fin_cases j <;> fin_cases k <;>
    simp [lower, blocks_00, blocks_01, blocks_10, blocks_11,
      one_apply, ← ite_and, and_comm]

lemma cold [TightFix E] (A : ThermalReg w) {f : PostMat A} (hf : Bound w f 0) :
    P.leak (E.cold A) (E.cold A) f = 0 := by
  have h : shear A f = tightShear hf :=
    MatrixIso.ext (funext (matrix A hf.moderate))
  rw [RowMaps.leak, h, P.paste_self, E.pack_cold, TightFix.run_tight]
  · exact dist_self _
  · exact lower_cost hf
  · exact lower_cost hf.neg

lemma mode [TightFix E] (M : ThermalReg w) (x : E A) {f : PostMat M}
    (hf : Bound w f 0) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x)
      (fun i => f i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) = 0 :=
  (par P _ _ x hf.moderate).trans (cold P M hf)

private lemma cost_two {c : ι → ℂ} (hc : Bound w c 0) :
    Bound w (fun i => !![1, 0; c i, 1]) 0 := by
  let k : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hk := hc.smul (bound_const w k)
  rw [add_zero] at hk
  refine ((bound_one w).add hk).congr (.of_forall fun i => ?_)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [k]

private def shot {c : ι → ℂ} (hc : Bound w c 0) : double w ⇝ double w where
  mat i := !![1, 0; c i, 1]
  back i := !![1, 0; -c i, 1]
  ok := .tight
    (fun _ => by ext a b; fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two])
    (fun _ => by ext a b; fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two])
    (cost_two hc) (cost_two hc.neg)

private lemma shear_shot (A : ThermalReg w) {c : ι → ℂ} (hc : Bound w c 0) :
    shear A (fun i => c i • 1) = shot hc ⨷ idG := by
  apply MatrixIso.ext; funext i
  rw [matrix A (hc.smul (bound_one w (N := A))).moderate, MatrixIso.mat_par, MatrixIso.mat_idG]
  ext ⟨j, a⟩ ⟨k, a'⟩
  change Fin 2 at j k
  fin_cases j <;> fin_cases k <;>
    simp [shot, lower, blocks_00, blocks_01, blocks_10, blocks_11]

lemma one [TightFix E] (x : E A) : P.leak x x (fun _ => 1) = 0 := by
  have hc := bound_const w (1 : ℂ)
  have h : shear A (fun _ => 1) = shot hc ⨷ idG := by
    simpa only [one_smul] using (shear_shot A hc)
  rw [RowMaps.leak, P.paste_self, h, run_par, run_id,
    TightFix.run_tight (shot hc) (cost_two hc) (cost_two hc.neg)]
  exact dist_self _

lemma fee {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) (x y : E A) {t : ℝ} (ht : 0 ≤ t) :
    P.leak x y (Leakage.scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t := by
  have hc := (bound_rate w (-t)).mono (neg_nonpos.mpr ht)
  unfold RowMaps.leak
  have h : shear A (scale w (-t) (fun _ => 1)) = shot hc ⨷ idG :=
    shear_shot A hc
  rw [h]
  exact tail.shear _ _ ht _ (.of_forall fun _ => rfl)

end Derive

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
