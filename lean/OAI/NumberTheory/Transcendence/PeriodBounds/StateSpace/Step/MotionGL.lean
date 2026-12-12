module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionBalance
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionBase

/-!
# Basic GL facts

Adapted in part from OAI.NumberTheory.Transcendence.Schanuel.GridAction.Balance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Mirror

variable [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw] [TensorFacts] [GradeLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation:65 g:66 " ◫ " k:66 => Matrix.fromBlocks g 0 0 k

lemma act_one (x : StateSpace A t ι) : x.act 1 = x := by
  rw [as_unit (by simp), PrefixActions.one]

lemma act_mul {g h : Matrix ι ι ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (x : StateSpace A t ι) :
    x.act (g * h) = (x.act h).act g := by
  have e : (g*h) ◫ (g⁻¹*h⁻¹) = (g ◫ g⁻¹) * (h ◫ h⁻¹) := by
    simp [Matrix.fromBlocks_multiply]
  have u : |((g*h) ◫ (g⁻¹*h⁻¹)).det| = 1 := by
    rw [e, Matrix.det_mul, abs_mul, mirror hg, mirror hh, mul_one]
  rw [← fore u x x, e, PrefixActions.mul (mirror hg) (mirror hh),
    full (mirror hh), fore (mirror hg)]

lemma isometry_act {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) : Isometry (act g : StateSpace A t ι → _) := by
  refine Isometry.of_dist_eq fun x x' => ?_
  have h := mirror hg
  have hsq := congrArg (· ^ 2) ((PrefixActions.iso h).dist_eq (tensor x x) (tensor x' x))
  rw [full h, full h, sq_tensor, sq_tensor, dist_self, dist_self] at hsq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (add_right_cancel hsq)

lemma wMap_act {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) : WMap (act g : StateSpace A t ι → _) := by
  refine ⟨(isometry_act hg).continuous, fun u v hu => ?_⟩
  let y : StateSpace A t ι := Classical.ofNonempty
  let pair (a b : C(Circle, StateSpace A t ι)) : C(Circle, StateSpace A t (ι ⊕ ι)) :=
    ⟨_, wMap_tensor.continuous.comp (a.continuous.prodMk b.continuous)⟩
  have ctr (a b : C(Circle, StateSpace A t ι)) :
      wCenter (pair a b) = tensor (wCenter a) (wCenter b) :=
    (wMap_tensor.map _ _ _ fun _ => rfl).symm
  have h := mirror hg
  have heq := (PrefixActions.wm h).map (pair u (.const _ y))
    (pair v (.const _ (y.act g⁻¹))) fun z => by
      change actUnit _ (tensor (u z) y) = tensor (v z) (y.act g⁻¹)
      rw [full h, hu]
  rw [ctr, ctr, full h] at heq
  exact (inj heq).1

omit [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw] [TensorFacts] [GradeLaw] [Digit] in
lemma continuousAt_mirror {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    ContinuousAt (fun a => a ◫ a⁻¹) g := by
  have c : Continuous (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => p.1 ◫ p.2) :=
    continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
  exact c.continuousAt.comp₂ continuousAt_id (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hg))

lemma continuousAt_act (p : Matrix ι ι ℝ × StateSpace A t ι) (h : p.1.det ≠ 0) :
    ContinuousAt (Function.uncurry act) p := by
  have lip : LipschitzWith 1 (gradeQ : StateSpace A t (ι ⊕ ι) → _) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa using le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (sq_grade x y)) dist_nonneg
  have pr := wMap_tensor.continuous.comp (continuous_snd.prodMk continuous_snd) |>.tendsto p
  simp only [Function.comp_def, Function.uncurry_apply_pair] at pr
  rw [Function.uncurry_def]
  simp only [act_def]
  refine lip.continuous.continuousAt.comp (PrefixActions.tends (mirror h)
    ((continuousAt_mirror h).tendsto.comp (continuous_fst.tendsto p))
    ((continuous_fst.matrix_det.continuousAt.eventually_ne h).mono fun _ => mirror) pr)

lemma compact (w : ℝ) (a : Bond) {s : Set (Matrix ι ι ℝ)}
    (hg : ∀ g ∈ s, g.det ≠ 0) (c : IsCompact s) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ g ∈ s, (x.act g).Close b S := by
  obtain ⟨b,r⟩ := PrefixActions.compact w (a + a)
    (c.image_of_continuousOn (f := fun g => g ◫ g⁻¹) fun g gm =>
      (continuousAt_mirror (hg g gm)).continuousWithinAt)
  refine ⟨b, ?_⟩
  intro A _ _ t wt S x hx g gm
  rw [act_def]
  exact close_gradeQ (r wt (close_tensor hx hx) _ ⟨g,gm,rfl⟩ (mirror (hg g gm)))

lemma localized_act {x : StateSpace A t ι} (hx : x.Localized) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).Localized := by
  rw [act_def]
  exact localized_gradeQ (PrefixActions.localized (localized_tensor hx hx) (mirror hg))

lemma act_perm (e : Equiv.Perm ι) (x : StateSpace A t ι) :
    x.act ((1 : Matrix ι ι ℝ).submatrix e.symm id) = x.reindex e := by
  have h : |((1 : Matrix ι ι ℝ).submatrix e.symm id).det| = 1 := by
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e.symm) with h | h <;> rw [h] <;> simp
  rw [as_unit h]
  apply ext
  exact tendsto_nhds_unique (PrefixActions.implemented h (CodeLaw.perm e) x)
    ((AmbientSpace.tendsto_rho (lives (x.reindex e))).congr fun n =>
      congrArg (AmbientSpace.embed t) (rho_reindex _ _ _))

lemma act_reindex {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).act (Matrix.reindex e e g) = (x.act g).reindex e := by
  have k : |((Matrix.reindex e e g) ◫ g⁻¹).det| = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_reindex_self,
      ← Matrix.det_fromBlocks_zero₂₁ _ 0 _]; exact mirror hg
  have a := escort (mirror hg) (e.sumCongr (Equiv.refl _))
    (k := (Matrix.reindex e e g) ◫ g⁻¹) (by ext (i|i) (j|j) <;> rfl) (x.tensor x)
  rw [full (mirror hg), reindex_tensor, reindex_tensor, full k] at a
  exact (inj a).1.symm

lemma act_tensor {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).act (Matrix.fromBlocks g 0 0 h) = (x.act g).tensor (y.act h) := by
  have k : |((g ◫ h) ◫ (g⁻¹ ◫ h⁻¹)).det| = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, mul_mul_mul_comm,
      ← Matrix.det_fromBlocks_zero₂₁ _ 0 _, ← Matrix.det_fromBlocks_zero₂₁ h 0 _]
    rw [abs_mul, mirror hg, mirror hh, mul_one]
  have a := escort (det_join (mirror hg) (mirror hh)) (Equiv.sumSumSumComm ..)
    (k := (g ◫ h) ◫ (g⁻¹ ◫ h⁻¹)) (by ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl)
    ((x.tensor x).tensor (y.tensor y))
  rw [convoy (mirror hg) (mirror hh), full (mirror hg), full (mirror hh),
    zip_tensor, zip_tensor, full k] at a
  exact (inj a).1.symm

lemma implement {g : Matrix ι ι ℝ} (hg : |g.det| = 1) {p} (hp : BatchCode g p) (x : StateSpace A t ι) :
    Tendsto (fun n => AmbientSpace.embed t (run (p n) (x.rho n))) atTop (𝓝 (x.act g).val) := by
  rw [as_unit hg]
  exact PrefixActions.implemented hg hp x

lemma implement_rate (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {n}, b.Ready S n → ∀ {g : Matrix ι ι ℝ}, |g.det| = 1 →
          ∀ p : Equiv.Perm (box ι n), Implements K g p →
            dist (AmbientSpace.embed t (run p (x.rho n))) (x.act g).val ≤ b.fee n := by
  obtain ⟨b,r⟩ := PrefixActions.single (ι := ι) w a K
  refine ⟨b, ?_⟩
  intro A _ _ t wt S x hx n hn g hg
  rw [as_unit hg]
  exact r wt hx hn hg

lemma len_unit [CoreBoundFacts]
    {g : Matrix ι ι ℝ} (hg : |g.det| = 1) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.act g).length = x.length := by
  rw [as_unit hg]
  exact PrefixActions.len hg hx

omit [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw] [TensorFacts] [GradeLaw] [A.FlagInterpolation] [A.Fold] in
lemma act_positive_scalar (s : ℝ) (x : StateSpace A t ι) :
    x.act ((Real.exp s) • (1 : Matrix ι ι ℝ)) = x.dial s := by
  unfold dial dialMatrix
  congr 2
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Mirror

theorem RunLaw.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw] [TensorFacts] [GradeLaw] : RunLaw where
  implement := Mirror.implement

theorem RateLaw.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw] [TensorFacts] [GradeLaw] : RateLaw where
  implement_rate := Mirror.implement_rate
  batch_code := PrefixActions.batch_code

theorem GLBase.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw] [TensorFacts] [GradeLaw] [CoreBoundFacts] : GLBase where
  act_one := Mirror.act_one
  act_mul := Mirror.act_mul
  isometry_act := Mirror.isometry_act
  wMap_act := Mirror.wMap_act
  continuousAt_act := Mirror.continuousAt_act
  localized_act := Mirror.localized_act
  act_perm := Mirror.act_perm
  act_positive_scalar := Mirror.act_positive_scalar
  act_reindex := Mirror.act_reindex
  act_tensor := Mirror.act_tensor
  compact := Mirror.compact
  len_unit := Mirror.len_unit

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
