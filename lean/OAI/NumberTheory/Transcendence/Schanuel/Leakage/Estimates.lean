module
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.ExceptionalRows
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.PermutationBound

/-!
# Basic estimates for leakage

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

variable [ShearLaws] {E : ThermalSystem w} {V M : ThermalReg w}
variable (P : RowMaps E.cold)

theorem null_sums (x y : E V) {J : Type} (f : J → PostMat V)
    (hf : ∀ j, Bound w (f j) 0)
    (h : ∀ j, P.leak x y (f j) = 0) (s : Finset J) :
    P.leak x y (fun i => ∑ j ∈ s, f j i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, P.law.zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply le_antisymm _ (P.law.nonneg ..)
    refine (P.law.add x y (hf a).moderate (bound_sum s f (fun j _ => hf j)).moderate).trans ?_
    rw [ih, h a, add_zero]

theorem null_perm [TightFix E] (x : E V)
    (p : ∀ i, Equiv.Perm (V i)) (hp : run (MatrixIso.perm p) x = x)
    {f : PostMat M} (hf : Bound w f 0) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) (fun i => f i ⊗ₖ (p i).pmat ℂ) = 0 := by
  let t : M ◇ V ⇝ M ◇ V := idG ⨷ MatrixIso.perm p
  have ht : Moderate w t.mat := ((bound_one w).kronecker (bound_pmat w p)).moderate
  let g : PostMat (M ◇ V) := fun i => f i ⊗ₖ (1 : Matrix (V i) (V i) ℂ)
  have hg : Moderate w g := (hf.kronecker (bound_one w)).moderate
  have e := P.law.pre t (E.cold M ⊠ x) (E.cold M ⊠ x) ht hg
  have ht' : run t (E.cold M ⊠ x) = E.cold M ⊠ x := by unfold t; rw [run_par, run_id, hp]
  rw [ht'] at e
  refine Eq.trans ?_ (e.trans (P.law.mode M x hf))
  apply P.law.congr
  refine .of_forall fun i => ?_
  dsimp [t,g]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

section

variable {band : ∀ i, Band (V i)} {o : E V}
variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

/-- A fee applies with any number of parallel modes. -/
theorem mode_fee (tail : P.Tailed fee) (x y : E V) (M : ThermalReg w)
    {t : ℝ} (ht : 0 ≤ t) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ y)
      (scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t := by
  have e := P.law.par' (E.cold M) x y ((moderate_one w).scale (-t))
  refine le_trans (le_of_eq (Eq.trans ?_ e)) (P.law.fee tail x y ht)
  apply P.law.congr
  refine .of_forall fun i => ?_
  rw [scale, scale, kronecker_smul, one_kronecker_one]

/-- Endpoint transfer from the safe anchor at extra attenuation. -/
theorem transfer (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (x : E V) {t ζ : ℝ} (ht : 0 ≤ t) (hζ : 0 ≤ ζ)
    (h : max (fee x o t) (fee o x t) ≤ ζ)
    {A : PostMat (M ◇ V)} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i)) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) (scale w (-(2*t)) A) ≤ 1000*ζ := by
  let X := E.cold M ⊠ x
  let O := E.cold M ⊠ o
  let B : PostMat (M ◇ V) := scale w (-t) (fun _ => 1)
  have hB : Moderate w B := (moderate_one w).scale (-t)
  have e : scale w (-(2*t)) A = (fun i => B i * A i * B i) := by
    rw [show -(2*t) = (-t) + (-t) by ring, ← scale_scale]
    funext i
    dsimp [B,scale]
    rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]
  rw [e]
  have hX : P.leak X O B ≤ 2*ζ :=
    (mode_fee P tail x o M ht).trans (by gcongr; exact (max_le_iff.mp h).1)
  have hO : P.leak O X B ≤ 2*ζ :=
    (mode_fee P tail o x M ht).trans (by gcongr; exact (max_le_iff.mp h).2)
  refine (P.law.mul X O X (hB.mmul hb.moderate) hB).trans ?_
  have hz : P.leak O O A = 0 := safe M A hb hm
  linarith only [hz, hX, hO, hζ, P.law.mul O O X hB hb.moderate]

/-- Uniform diagonal resize allowance; all rows. -/
theorem diag_all [TightFix E] [HasHol E]
    (x y : E V) {A : PostMat (M ◇ V)} (ha : Moderate w A)
    {S : ℝ} (hS : 0 ≤ S)
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp (S / w.temp i)) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ y)
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i)
      ≤ P.leak (E.cold M ⊠ x) (E.cold M ⊠ y) A + 4 * S := by
  have ht : Tendsto (Failure.frac (M := M) (fun _ => Finset.univ)) w.U (𝓝 1) := by
    refine tendsto_const_nhds.congr fun i => ?_
    unfold Failure.frac
    rw [Finset.card_univ, ← Frame.dim, div_self (M.dim_pos _).ne']
  simpa using P.law.diag (E.cold M ⊠ x) y ha S _ 1 hS ht d (by simpa using hd)

/-- Suppress discrepancy on a few rows by transferring to the safe anchor
at greater attenuation and restoring only the affected rows. -/
theorem few_rows [TightFix E] [HasHol E] (tail : P.Tailed fee)
    (safe : P.BandInvariant band o)
    (x : E V) {T ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (h : max (fee x o T) (fee o x T) ≤ ζ)
    {A : PostMat (M ◇ V)} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i))
    (bad : ∀ i, Finset (M i))
    (hz : ∀ᶠ i in w.U, ∀ k ∉ bad i, ∀ a b, A i (k,a) b = 0) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) A ≤
      1000*ζ + 8*T*Real.sqrt (Failure.limit bad) := by
  let B := scale w (-(2*T)) A
  let d (i) (k : M i) : ℂ := Real.exp ((if k ∈ bad i then 2*T else 0)/w.temp i)
  have hB : Moderate w B := hb.moderate.scale _
  have ht := transfer P tail safe x hT hζ h hb hm
  change P.leak _ _ B ≤ _ at ht
  have hp := P.law.diag (E.cold M ⊠ x) x hB (2*T) bad _ (by positivity)
    (Failure.tendsto bad) d (.of_forall fun i k => by simp [d,-Complex.ofReal_exp])
  refine le_trans (le_of_eq ?_) (hp.trans (by linarith only [ht]))
  apply P.law.congr
  filter_upwards [hz] with i hi
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  refine Matrix.ext fun ⟨k,a⟩ b => ?_
  rw [diagonal_mul]
  dsimp [B,d,scale]
  rw [mul_one]
  by_cases h : k ∈ bad i
  · rw [ite_eq_left h, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_div, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  · rw [hi k h, mul_zero, mul_zero]

end

theorem safe_of_span [TightFix E] {band : ∀ i, Band (V i)}
    {G : Type} [Finite G] (p : G → ∀ i, Equiv.Perm (V i))
    (hb : ∀ᶠ i in w.U, band i ≤ Submodule.span ℂ (range fun g => (p g i).pmat ℂ))
    (o : E V) (fix : ∀ g, run (MatrixIso.perm (p g)) o = o) :
    P.BandInvariant band o := by
  let := Fintype.ofFinite G
  refine RowMaps.BandInvariant.mono ?_ hb
  intro M A ht ha
  obtain ⟨c,hc,e⟩ := perm_coefficients_cloud V M M p A ha ht
  refine (P.law.congr (E.cold M ⊠ o) (E.cold M ⊠ o) e).trans ?_
  exact null_sums P (E.cold M ⊠ o) (E.cold M ⊠ o) (fun g i => c g i ⊗ₖ (p g i).pmat ℂ) (fun g =>
      ((hc g).kronecker (bound_pmat w (p g))).mono (add_zero _).le)
    (fun g => null_perm (M := M) P o (p g) (fix g) (f := c g) (hc g)) Finset.univ

omit [ShearLaws] in
theorem select {A : ι → Type*} [∀ i, Nonempty (A i)]
    {p : ∀ i, A i → Prop} (h : ∀ᶠ i in w.U, ∃ a, p i a) :
    ∃ a : ∀ i, A i, ∀ᶠ i in w.U, p i (a i) := by
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp h
  choose! a ha using h
  exact ⟨a, mem_of_superset hs ha⟩

/-- Leakage price with cold modes and uniform attenuation. -/
def loss (M : ThermalReg w) (x y : E V) (s : ℝ) (A : PostMat (M ◇ V)) :=
  P.leak (E.cold M ⊠ x) (E.cold M ⊠ y) (scale w (-s) A)

theorem loss_add (x y : E V) (s : ℝ) {A B : PostMat (M ◇ V)}
    (ha : Bound w A 0) (hb : Bound w B 0) :
    loss P M x y s (fun i => A i + B i) ≤ loss P M x y s A + loss P M x y s B := by
  unfold loss
  refine le_trans (le_of_eq ?_) (P.law.add _ _ (ha.moderate.scale (-s)) (hb.moderate.scale (-s)))
  apply P.law.congr
  exact .of_forall fun i => smul_add _ (A i) (B i)

theorem loss_scalar [TightFix E] (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0)
    (h : ∀ᶠ i in w.U, ∃ c : Matrix (M i) (M i) ℂ, A i = c ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) :
    loss P M x x s A = 0 := by
  obtain ⟨c,hc⟩ := select h
  have hb : Bound w c 0 := by
    refine ha.of_norm_le ?_
    filter_upwards [hc] with i hi
    rw [hi, l2_opNorm_kronecker, norm_one, mul_one]
  refine Eq.trans ?_ (P.law.mode M x ((hb.scale (-s)).mono (by simpa)))
  apply P.law.congr
  filter_upwards [hc] with i hi
  rw [scale, scale, hi, smul_kronecker]

theorem loss_ribbon [TightFix E] (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {A B : PostMat (M ◇ V)}
    (ha : Bound w A 0) (hb : Bound w B 0)
    (h : ∀ᶠ i in w.U, ∃ c : Matrix (M i) (M i) ℂ,
      B i = A i + c ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) :
    loss P M x x s A = loss P M x x s B := by
  have h₁ : loss P M x x s (fun i => B i - A i) = 0 := by
    refine loss_scalar P x hs (hb.sub ha) ?_
    filter_upwards [h] with i hi
    obtain ⟨c,hc⟩ := hi
    exact ⟨c, by rw [hc, add_sub_cancel_left]⟩
  have h₂ : loss P M x x s (fun i => A i - B i) = 0 := by
    refine loss_scalar P x hs (ha.sub hb) ?_
    filter_upwards [h] with i hi
    obtain ⟨c,hc⟩ := hi
    refine ⟨-c, ?_⟩
    rw [hc, sub_add_cancel_left]
    exact Matrix.ext fun _ _ => (neg_mul _ _).symm
  apply le_antisymm
  · simpa only [sub_add_cancel, h₂, zero_add] using loss_add P x x s (ha.sub hb) hb
  simpa only [sub_add_cancel, h₁, zero_add] using loss_add P x x s (hb.sub ha) ha

theorem loss_unitary [TightFix E] (x y : E V) (s : ℝ)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0) (B : PostMat (M ◇ V))
    (h : ∀ᶠ i in w.U, ∃ U ∈ unitaryGroup (M i) ℂ,
      B i = (U ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) :
    loss P M x y s B = loss P M x y s A := by
  obtain ⟨U,hU⟩ := select h
  refine Eq.trans ?_ (P.law.unitary _ y U
    (hU.mono fun _ hi => hi.1.1) (ha.moderate.scale (-s)))
  apply P.law.congr
  filter_upwards [hU] with i hi
  rw [scale, scale, hi.2, Matrix.mul_smul]

theorem loss_diag [TightFix E] [HasHol E] (x y : E V) (s : ℝ)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0) (B : PostMat (M ◇ V))
    {S : ℝ} (hs : 0 ≤ S)
    (h : ∀ᶠ i in w.U, ∃ d : M i → ℂ, (∀ k, ‖d k‖ ≤ Real.exp (S / w.temp i)) ∧
      B i = (diagonal d ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) :
    loss P M x y s B ≤ loss P M x y s A + 4 * S := by
  obtain ⟨d,hd⟩ := select h
  refine le_trans (le_of_eq ?_)
    (diag_all P x y (ha.moderate.scale (-s)) hs d (hd.mono fun _ hi => hi.1))
  apply P.law.congr
  filter_upwards [hd] with i hi
  rw [scale, scale, hi.2, Matrix.mul_smul]

theorem loss_few [TightFix E] [HasHol E]
    {band : ∀ i, Band (V i)} {o : E V}
    {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {T ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (h : max (fee x o T) (fee o x T) ≤ ζ)
    {A : PostMat (M ◇ V)} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i))
    (bad : ∀ i, Finset (M i))
    (hz : ∀ᶠ i in w.U, ∀ k ∉ bad i, ∀ a b, A i (k,a) b = 0) :
    loss P M x x s A ≤ 1000*ζ + 8*T*Real.sqrt (Failure.limit bad) := by
  refine few_rows P tail safe x hT hζ h ((hb.scale (-s)).mono (by simpa))
    (hm.mono fun _ hi => hi.smul _) bad ?_
  filter_upwards [hz] with i hi k hk a b
  rw [scale, Matrix.smul_apply, hi k hk, smul_zero]
