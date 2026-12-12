module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.DimensionRatio

/-!
# Asymptotic bound on matrix norm

`Fare w M r`: the matrix family M costs at most r at temperature of w.
This concerns **only** operator norm: we are measuring here what happens
at the hub/origin. In particular this is unrelated to any complexity
cost needed to implement M across sites.

`Fare w M 0` is definitionally `MatrixIso.Tight w.U w.temp M`.
Cf. also `MovingFlags.Germ` for growth regimes on scalar germs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- Scalar version; one-sided! -/
def Toll (w : ThermalScale ι) (f : ι → ℝ) (r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → ∀ᶠ i in w.U, f i ≤ Real.exp (s / w.temp i)

/-- A bound on cost in operator norm. -/
def Fare (w : ThermalScale ι) {X Y : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
    (M : ∀ i, Matrix (Y i) (X i) ℂ) (r : ℝ) : Prop :=
  Toll w (fun i => ‖M i‖) r

variable {w : ThermalScale ι} {r s : ℝ}

namespace Toll

variable {f g : ι → ℝ}

lemma mono (h : Toll w f r) (e : r ≤ s) : Toll w f s :=
  fun _ ht => h _ (e.trans_lt ht)

lemma of_gt (h : ∀ s : ℝ, r < s → Toll w f s) : Toll w f r := by
  intro t ht
  obtain ⟨s,hs,hst⟩ := exists_between ht
  exact h s hs t hst

lemma of_eventually_le (h : Toll w f r) (e : ∀ᶠ i in w.U, g i ≤ f i) : Toll w g r := by
  intro s hs
  filter_upwards [h s hs, e] with i hi hi'
  exact hi'.trans hi

lemma of_le (h : Toll w f r) (e : ∀ i, g i ≤ f i) : Toll w g r :=
  h.of_eventually_le (.of_forall e)

lemma of_bound (h : ∀ᶠ i in w.U, f i ≤ Real.exp (r / w.temp i)) : Toll w f r := by
  intro s hs
  filter_upwards [h] with i hi
  exact hi.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs.le (w.temp_pos i).le))

lemma exp (r : ℝ) : Toll w (fun i => Real.exp (r / w.temp i)) r :=
  of_bound (.of_forall fun _ => le_rfl)

lemma zero : Toll w (fun _ => 0) r :=
  (exp r).of_le fun _ => (Real.exp_pos _).le

lemma const (c : ℝ) : Toll w (fun _ => c) 0 := by
  intro s hs
  have ht : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  have hc := ht.const_mul c
  rw [mul_zero] at hc
  filter_upwards [hc.eventually (ge_mem_nhds hs)] with i hi
  exact ((le_div_iff₀ (w.temp_pos i)).mpr hi).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

lemma mul (h : Toll w f r) (k : Toll w g s) (hg : ∀ i, 0 ≤ g i) :
    Toll w (fun i => f i * g i) (r+s) := by
  intro t ht
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
  filter_upwards [h x hx, k (t - x) (by linarith)] with i hi hj
  exact (mul_le_mul hi hj (hg i) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, ← add_div, add_sub_cancel])

lemma max (h : Toll w f r) (k : Toll w g r) :
    Toll w (fun i => max (f i) (g i)) r := by
  intro s hs
  filter_upwards [h s hs, k s hs] with i hi hj
  exact max_le hi hj

lemma add (h : Toll w f r) (k : Toll w g r) : Toll w (fun i => f i + g i) r := by
  have h' := (h.max k).mul (const 2) fun _ => zero_le_two
  rw [add_zero] at h'
  apply h'.of_le
  intro i
  rw [mul_two]
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma of_mild_log (h : w.pace.Mild (fun i => Real.log (f i))) : Toll w f 0 := by
  intro s hs
  have h' : ∀ᶠ i in w.U, w.eps i * Real.log (f i) ≤ s := by
    simpa using h 1 one_pos s hs
  filter_upwards [h'] with i hi
  rcases le_or_gt (f i) 0 with hi'|hi'
  · exact hi'.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp hi']
  rw [mul_comm] at hi
  exact ((le_div_iff₀ (w.eps_pos i)).mpr hi).trans
    (div_le_div_of_nonneg_left hs.le (w.temp_pos i) (w.temp_le i))

lemma nonneg (h : Toll w (fun _ => 1) r) : 0 ≤ r := by
  by_contra! hr
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨i,hi⟩ := (h _ hs).exists
  exact (div_neg_of_neg_of_pos hs' (w.temp_pos i)).not_ge (Real.one_le_exp_iff.mp hi)

end Toll

lemma fare_zero_iff {X Y : Frame ι} (M : Mats Y X) :
    Fare w M 0 ↔ MatrixIso.Tight w.U w.temp M :=
  Iff.rfl

namespace Fare

variable {X Y Z T : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (Z i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (X i)]
  {M N : ∀ i, Matrix (Y i) (X i) ℂ}

lemma toll (h : Fare w M r) : Toll w (fun i => ‖M i‖) r := h

lemma of_toll (h : Toll w (fun i => ‖M i‖) r) : Fare w M r := h

lemma mono (h : Fare w M r) (e : r ≤ s) : Fare w M s := h.toll.mono e

lemma of_gt (h : ∀ s : ℝ, r < s → Fare w M s) : Fare w M r := Toll.of_gt h

lemma congr (h : Fare w M r) (e : ∀ᶠ i in w.U, M i = N i) : Fare w N r :=
  h.toll.of_eventually_le (e.mono fun _ hi => by rw [hi])

lemma of_bound (h : ∀ᶠ i in w.U, ‖M i‖ ≤ Real.exp (r / w.temp i)) : Fare w M r :=
  Toll.of_bound h

lemma of_bdd {C : ℝ} (h : ∀ᶠ i in w.U, ‖M i‖ ≤ C) : Fare w M 0 :=
  (Toll.const C).of_eventually_le h

lemma zero : Fare w (fun i => (0 : Matrix (Y i) (X i) ℂ)) r :=
  of_bound (.of_forall fun _ => by rw [norm_zero]; exact (Real.exp_pos _).le)

lemma one : Fare w (fun i => (1 : Matrix (X i) (X i) ℂ)) 0 :=
  of_bdd (.of_forall fun _ => l2_opNorm_one_le)

lemma one_nonneg [∀ i, Nonempty (X i)] (h : Fare w (fun i => (1 : Matrix (X i) (X i) ℂ)) r) :
    0 ≤ r :=
  Toll.nonneg (w := w) (h.toll.of_le fun _ => norm_one.ge)

lemma add (h : Fare w M r) (k : Fare w N r) : Fare w (fun i => M i + N i) r :=
  (h.toll.add k.toll).of_le fun _ => norm_add_le ..

lemma neg (h : Fare w M r) : Fare w (fun i => -M i) r :=
  h.toll.of_le fun _ => (norm_neg _).le

lemma sub (h : Fare w M r) (k : Fare w N r) : Fare w (fun i => M i - N i) r := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma smul (h : Fare w M r) {c : ι → ℂ} (k : Toll w (fun i => ‖c i‖) s) :
    Fare w (fun i => c i • M i) (s+r) :=
  (k.mul h.toll (fun _ => norm_nonneg _)).of_le fun _ => norm_smul_le ..

lemma fromRows (h : Fare w M r)
    {P : ∀ i, Matrix (Z i) (X i) ℂ} (k : Fare w P r) :
    Fare w (fun i => fromRows (M i) (P i)) r :=
  (h.toll.add k.toll).of_le fun _ => l2_opNorm_fromRows ..

section
variable [∀ i, DecidableEq (Z i)]

lemma mul (h : Fare w M r) {P : ∀ i, Matrix (X i) (Z i) ℂ} (k : Fare w P s) :
    Fare w (fun i => M i * P i) (r+s) :=
  (h.toll.mul k.toll (fun _ => norm_nonneg _)).of_le fun _ => l2_opNorm_mul ..

lemma kron (h : Fare w M r) {P : ∀ i, Matrix (T i) (Z i) ℂ} (k : Fare w P s) :
    Fare w (fun i => M i ⊗ₖ P i) (r+s) :=
  (h.toll.mul k.toll (fun _ => norm_nonneg _)).of_le fun _ => l2_opNorm_kronecker_le ..

lemma fromCols (h : Fare w M r) {P : ∀ i, Matrix (Y i) (Z i) ℂ} (k : Fare w P r) :
    Fare w (fun i => fromCols (M i) (P i)) r :=
  (h.toll.add k.toll).of_le fun _ => l2_opNorm_fromCols ..

lemma fromBlocks {B : ∀ i, Matrix (Y i) (Z i) ℂ}
    {C : ∀ i, Matrix (T i) (X i) ℂ} {D : ∀ i, Matrix (T i) (Z i) ℂ}
    (h : Fare w M r) (k : Fare w B r) (l : Fare w C r) (m : Fare w D r) :
    Fare w (fun i => fromBlocks (M i) (B i) (C i) (D i)) r :=
  ((h.toll.add k.toll).add (l.toll.add m.toll)).of_le fun _ => l2_opNorm_fromBlocks ..

lemma submatrix {f : ∀ i, T i → Y i} {g : ∀ i, Z i → X i}
    (h : Fare w M r) (hf : ∀ i, Function.Injective (f i))
    (hg : ∀ i, Function.Injective (g i)) :
    Fare w (fun i => (M i).submatrix (f i) (g i)) r :=
  h.toll.of_le fun i => l2_opNorm_submatrix_le (hf i) (hg i) _

lemma reindex (h : Fare w M r) (e : ∀ i, Y i ≃ T i) (f : ∀ i, X i ≃ Z i) :
    Fare w (fun i => Matrix.reindex (e i) (f i) (M i)) r :=
  h.toll.of_le fun _ => (l2_opNorm_reindex ..).le

end

lemma isometry (h : ∀ i, (M i)ᴴ * M i = 1) : Fare w M 0 :=
  of_bdd (C := 1) (.of_forall fun i => by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, sq, ← l2_opNorm_conjTranspose_mul_self,
      h, one_pow]
    exact l2_opNorm_one_le)

variable [∀ i, DecidableEq (Y i)]

lemma conjTranspose (h : Fare w M r) : Fare w (fun i => (M i)ᴴ) r :=
  h.toll.of_le fun _ => (l2_opNorm_conjTranspose _).le

lemma orth (h : ∀ i, M i * (M i)ᴴ = 1) : Fare w M 0 := by
  have k : Fare w (fun i => (M i)ᴴ) 0 := isometry fun i => by simpa using h i
  simpa using k.conjTranspose

end Fare
