module
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Estimates
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Radial
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Diagonal

/-!
# Leakage: shrinking and extracting

Two uses of analytic lenses for leakage. In the shrinking estimate we
pay to change attenuation, but **only on a small fraction** of rows.
High rows of the lens have already been amplified analytically, for free.
In extraction we use all rows.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)

variable {V : ThermalReg w} {D : ι → ℕ} [∀ i, NeZero (D i)]
variable {η H : ℝ}

local notation "M" => mode w D

/-- Simultaneous evaluations; row-wise and internally varying. -/
def samples (f : ∀ i, ℂ → ModeRow (V i) (D i))
    (z : ∀ i, Fin (D i) → ℂ) : PostMat (M ◇ V) :=
  fun i => rows (fun k => f i (z i k))

omit [∀ i, NeZero (D i)] in
theorem array_bound (tune : Tuned w D η H)
    (A : ∀ i, Fin (D i) → ModeRow (V i) (D i))
    {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ᶠ i in w.U, ∀ k, ‖A i k‖ ≤ c) :
    Bound w (fun i => rows (A i)) 0 := by
  rw [← add_zero (0:ℝ)]
  refine tune.bound_sqrt.of_norm_le_mul (bound_const w c) ?_
  filter_upwards [ha] with i hi
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hc]
  simpa using norm_rows hc hi

variable {f : ∀ i, ℂ → ModeRow (V i) (D i)}

theorem samples_bound (tune : Tuned w D η H)
    (hf : ∀ᶠ i in w.U, Calm (f i))
    {z : ∀ i, Fin (D i) → ℂ}
    (hz : ∀ᶠ i in w.U, ∀ k, ‖z i k‖ ≤ 1) :
    Bound w (samples f z) 0 :=
  array_bound tune _ zero_le_one ((hf.and hz).mono fun _ h k => h.1.norm_le _ (h.2 k))

variable {A : ∀ i, ℂ → ModeMat (V i) (D i)}

omit [∀ i, NeZero (D i)] in
theorem lens_bound (tune : Tuned w D η H)
    (ha : ∀ᶠ i in w.U, Lens (f i) (A i))
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Bound w (fun i => A i (z i)) 0 := by
  apply tune.bound_sqrt.of_norm_le
  filter_upwards [ha] with i hi
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hi.norm_le _ (hz i)

variable {E : ThermalSystem w} (P : RowMaps E.cold)

def Outer (x y : E V) (f : ∀ i, ℂ → ModeRow (V i) (D i)) (s L : ℝ) : Prop :=
  ∀ z : ∀ i, Fin (D i) → ℂ, (∀ᶠ i in w.U, ∀ k, ‖z i k‖ = 1) →
    loss P M x y s (samples f z) ≤ L

def Inner (x : E V) (f : ∀ i, ℂ → ModeRow (V i) (D i)) (H s L : ℝ) : Prop :=
  ∀ z : ∀ i, Fin (D i) → ℂ, (∀ᶠ i in w.U, ∀ k, ‖z i k‖ ≤ exp (-H)) →
    loss P M x x s (samples f z) ≤ L

section
variable [ShearLaws] [HasHol E] [TightFix E] {x y : E V} {s L : ℝ}

/-- Transfer outer bound through a lens. -/
theorem lens_loss (tune : Tuned w D η H) (hf : ∀ᶠ i in w.U, Calm (f i))
    (ha : ∀ᶠ i in w.U, Lens (f i) (A i))
    (h : Outer P x y f s L) :
    loss P M x y s (fun i => A i 0) ≤ L := by
  refine P.law.maximum (A := M ◇ V)
    (fun i z => (exp (-s/w.temp i) : ℂ) • A i z)
    ?_ (fun z hz => (lens_bound tune ha z hz).moderate.scale (-s))
    _ _ ?_ (fun _ => 0) (by simp)
  · exact ha.mono fun _ hi => analyticOnNhd_const.smul hi.analytic
  intro t ht
  obtain ⟨z,hz⟩ := select (ha.mono fun i hi => hi.boundary _ (ht i))
  have hb := samples_bound tune hf (z := z) (hz.mono fun _ hi k => (hi.1 k).le)
  exact (loss_unitary P x y s hb (fun i => A i (t i)) (hz.mono fun _ hi => hi.2)).le.trans
    (h z (hz.mono fun _ hi => hi.1))

private def bendScale {d : ℕ} (H : ℝ) (j k : Fin d) : ℂ :=
  if k.val < j.val then 1 else ↑(exp (-((j.val:ℝ)*H)))

private theorem discount (x : E V) (s δ η H : ℝ) (hδ : 0 ≤ δ)
    (j : ∀ i, Fin (D i))
    (hlim : Tendsto (fun i => ((j i).val : ℝ) / D i) w.U (𝓝 (δ / η)))
    (hbig : ∀ᶠ i in w.U, δ / w.temp i ≤ ((j i).val : ℝ) * H)
    (A : PostMat (M ◇ V)) (ha : Bound w A 0) :
    loss P M x x s (fun i =>
      (diagonal (bendScale H (j i)) ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) ≤
      loss P M x x (s+δ) A + shrinkCost η δ := by
  let d (i) := (exp (δ/w.temp i) : ℂ) • bendScale H (j i)
  let bad i := Finset.Iio (j i)
  have hp : Tendsto (fun i => ((bad i).card : ℝ) / (M).dim i) w.U (𝓝 (δ / η)) := by
    refine hlim.congr fun i => ?_
    have : (M).dim i = D i := by change (Fintype.card (Fin (D i)) : ℝ) = _; simp
    rw [this, Fin.card_Iio]
  have hd : ∀ᶠ i in w.U, ∀ k, ‖d i k‖ ≤ exp ((if k ∈ bad i then δ else 0)/w.temp i) := by
    filter_upwards [hbig] with i hi k
    unfold d bad
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    simp only [Finset.mem_Iio, Fin.lt_def, bendScale]
    split
    · simp
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_add, Real.exp_le_exp, zero_div]
      linarith only [hi]
  refine le_trans (le_of_eq ?_) (P.law.diag (E.cold M ⊠ x) x
    (ha.moderate.scale (-(s+δ))) δ bad _ hδ hp d hd)
  apply P.law.congr
  refine .of_forall fun i => ?_
  unfold d
  rw [scale, scale, diagonal_smul, smul_kronecker, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div]
  rw [show -(s+δ) + δ = -s by ring]

/-- Shrink: estimate inner evaluations with *less attenuation* than
outer evaluations. Crucially the cost is small even summed over iterations:
the change in attenuation is paid only on a fraction of the rows. -/
theorem shrink (tune : Tuned w D η H) (hf : ∀ᶠ i in w.U, Calm (f i))
    (s δ : ℝ) (hδ : 0 < δ) (hd : δ < η)
    (h : Outer P x x f (s+δ) L) :
    Inner P x f H s (L + shrinkCost η δ) := by
  obtain ⟨j,hlim,hbig⟩ := tune.exists_low hδ hd
  intro z hz
  obtain ⟨B,hB⟩ := select ((hf.and hz).mono fun i hi =>
    hi.1.compress tune.2.1 (j i).val hi.2)
  have hl : ∀ᶠ i in w.U, Lens (f i) (B i) := hB.mono fun _ hi => hi.1
  have hle : exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr tune.2.1.le)
  have hb := samples_bound tune hf (z := z) (hz.mono fun _ hi k => (hi k).trans hle)
  refine le_trans ?_ ((discount P x s δ η H hδ.le j hlim hbig _
    (lens_bound tune hl (fun _ => 0) (by simp))).trans
      (add_le_add_left (lens_loss P tune hf hl h) _))
  refine (loss_unitary P x x s hb _ ?_).ge
  filter_upwards [hB] with i hi
  obtain ⟨U,hu,e⟩ := hi.2
  exact ⟨U,hu,e.symm⟩

end

variable {band : ∀ i, Band (V i)} {menu : Bool → Finset (Mask V)}
variable {target : ∀ i, ModeMat (V i) (D i)}
variable (blue : AnalyticData V D band η H menu target)

theorem end_lens :
    ∃ B : ∀ i, ℂ → ModeMat (V i) (D i), (∀ᶠ i in w.U, Lens (blue.F i) (B i)) ∧
      ∀ᶠ i in w.U, ∃ d : Fin (D i) → ℂ, (∀ k, ‖d k‖ ≤ exp (10000*η / w.temp i)) ∧
        target i = (diagonal d ⊗ₖ 1) * B i 0 := by
  obtain ⟨B,hB⟩ := select (blue.spec.mono fun _ hi => hi.target_calm.extract)
  refine ⟨B, hB.mono (fun _ hi => hi.1), ?_⟩
  filter_upwards [blue.spec,hB] with i hi he
  obtain ⟨c,hc,e⟩ := hi.target_jet
  let r : ℂ := Real.sqrt (D i)
  have hr : 1 ≤ ‖r‖ := by
    unfold r
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.one_le_sqrt]
    exact_mod_cast NeZero.one_le
  have hr0 : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr)
  refine ⟨r⁻¹ • c, fun k => ?_, ?_⟩
  · rw [Pi.smul_apply, norm_smul, norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans (hc k)
  · rw [e, he.2, diagonal_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv_cancel₀ hr0, one_smul]

include blue in
theorem target_bound (tune : Tuned w D η H) : Bound w target (10000*η) := by
  obtain ⟨B,hB,h⟩ := end_lens blue
  obtain ⟨d,hd⟩ := select h
  have hb := lens_bound tune hB (fun _ => 0) (by simp)
  have hdiag := bound_diagonal (d := d) (r := 10000*η) (hd.mono fun _ hi => hi.1)
  exact (((hdiag.kronecker (bound_one w (N := V))).mmul hb).mono (by simp)).congr
    (hd.mono fun _ hi => hi.2.symm)

/-- Jet extraction. -/
theorem finish [ShearLaws] [HasHol E] [TightFix E] {x y : E V} {L : ℝ}
    (tune : Tuned w D η H) (h : Outer P x y blue.F 0 L) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ y) target ≤ L + 4*(10000*η) := by
  obtain ⟨B,hB,hd⟩ := end_lens blue
  have hb := lens_bound tune hB (fun _ => 0) (by simp)
  have hn : 0 ≤ 10000*η := mul_nonneg (by norm_num) tune.1.le
  have hl := lens_loss P tune (blue.spec.mono fun _ hi => hi.target_calm) hB h
  have he := (loss_diag («M» := mode w D) P x y 0 hb target hn hd).trans (add_le_add_left hl _)
  simpa only [loss, neg_zero, scale_zero] using he
