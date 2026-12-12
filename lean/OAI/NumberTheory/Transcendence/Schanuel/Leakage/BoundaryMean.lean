module
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Estimates

/-!
# Leakage: masked disk submean

Given an analytic operator disk, a geometric return mask for each row,
and a leakage estimate after aligning the returns, integrate that estimate
to the center. Only require the masks to succeed on their good sets;
the cost of leaving exceptional rows unrotated is charged to an L² error.

-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)
open MeasureTheory

open scoped Classical

variable {V M : ThermalReg w} {E : ThermalSystem w}
variable {J : Type}
variable (masks : J → Mask V)
variable (p : ∀ i, M i → J)

def fails (z : Circle) : ∀ i, Finset (M i) :=
  Failure.badRows p (fun j => (masks j).goodᶜ) z

def route (m : Mask V) (z : Circle) : ∀ i, Equiv.Perm (V i) :=
  if z ∈ m.good then m.perm z else fun _ => Equiv.refl _

/-- Permute all good rows. -/
def paths (z : Circle) : M ◇ V ⇝ M ◇ V :=
  MatrixIso.perm fun i => (Equiv.refl _).prodShear (fun k => route (masks (p i k)) z i)

theorem paths_mat (z : Circle) (i : ι) :
    (paths masks p z).mat i = rowBlockDiagonal (fun k =>
      (route (masks (p i k)) z i).pmat ℂ) := by
  refine Matrix.ext fun ⟨k,a⟩ ⟨j,b⟩ => ?_
  by_cases h : k = j <;> simp [h, paths, rowBlockDiagonal_apply, Equiv.pmat_apply, Equiv.prodShear]

/-- Align rows back by inverse routing. -/
def align (z : Circle) (A : PostMat (M ◇ V)) : PostMat (M ◇ V) :=
  fun i => (paths masks p z).back i * A i

theorem paths_back (z : Circle) (i : ι) :
    (paths masks p z).back i = rowBlockDiagonal (fun k =>
      (route (masks (p i k)) z i).symm.pmat ℂ) := by
  refine Matrix.ext fun ⟨k,a⟩ ⟨j,b⟩ => ?_
  dsimp [paths, MatrixIso.perm]
  by_cases h : k = j <;> simp [h, rowBlockDiagonal_apply, Equiv.pmat_apply, Equiv.prodShear]

theorem align_bound (z : Circle) {A : PostMat (M ◇ V)}
    (ha : Bound w A 0) : Bound w (align masks p z A) 0 := by
  have hb : Bound w (paths masks p z).back 0 := bound_pmat w _
  exact (hb.mmul ha).mono (zero_add _).le

variable (P : RowMaps E.cold)

theorem align_loss [ShearLaws] (x : E V) (z : Circle) (s : ℝ)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0) :
    loss P M x x s (align masks p z A) =
      P.leak (E.cold M ⊠ x) (run (paths masks p z) (E.cold M ⊠ x)) (scale w (-s) A) := by
  let t := paths masks p z
  have ht : Moderate w (invG t).mat := (bound_pmat w _).moderate
  have e := P.law.post (invG t) (E.cold M ⊠ x) (run t (E.cold M ⊠ x))
    ht (ha.moderate.scale (-s))
  rw [run_inv] at e
  refine Eq.trans ?_ e
  apply P.law.congr
  refine .of_forall fun i => ?_
  rw [scale, scale, Matrix.mul_smul]
  rfl

variable [Finite J]

include P in
theorem loops (x y : E V)
    {B τ ω : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ τ)
    (h : ∀ j, (masks j).Success x y (fun z => run (MatrixIso.perm ((masks j).perm z)) x) B τ ω) :
    ∃ f : C(Circle, E (M ◇ V)),
      dist (E.cold M ⊠ y) (wCenter f) ≤ τ ∧
      ∀ z, dist (f z) (run (paths masks p z) (E.cold M ⊠ x)) ≤
        τ + B * Real.sqrt (Failure.limit (fails masks p z)) := by
  choose f hc hf hg using fun j => (h j).2
  refine ⟨P.loop p f, ?_, ?_⟩
  · rw [dist_comm, P.wCenter_loop, ← P.paint_const p y]
    exact P.dist_paint_le p _ _ hc
  intro z
  rw [← P.paint_const p x, P.run_block_paint p
    (fun j => MatrixIso.perm (route (masks j) z)) _
    (.of_forall (paths_mat masks p z))]
  refine Failure.dist_paint P p _ z (fun j => f j z) _ hb ht ?_ ?_
  · intro j hj
    have hj : z ∈ (masks j).good := not_not.mp hj
    rw [route, ite_eq_left hj]
    exact hg j z hj
  · intro j hj
    have e : (MatrixIso.perm (route (masks j) z) : V ⇝ V) = (idG : V ⇝ V) := by
      rw [route, ite_eq_right (show z ∉ (masks j).good from hj)]
      exact MatrixIso.ext (funext fun _ => Equiv.pmat_refl)
    rw [e, run_id]
    exact hf j z

theorem allowance {ω : ℝ} (hw : 0 < ω)
    (h : ∀ j, circleMeasure.real (masks j).goodᶜ ≤ ω)
    (a b : ℝ) (hb : 0 ≤ b) :
    ∃ c : C(Circle, ℝ),
      (∀ z, a + b * Real.sqrt (Failure.limit (fails masks p z)) ≤ c z) ∧
      (∫ z, c z ∂circleMeasure) ≤ a + b * Real.sqrt (2*ω) := by
  obtain ⟨f,hf,hI⟩ := Failure.majorant p (fun j => (masks j).goodᶜ)
    (fun j => (masks j).isOpen_good.isClosed_compl) (b := 2*ω)
    (fun j => (h j).trans_lt (by linarith only [hw]))
  refine ⟨⟨fun z => a + b * Real.sqrt (f z), by fun_prop⟩,
    fun z => add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hf z)) hb), ?_⟩
  change (∫ z, a + b * Real.sqrt (f z) ∂circleMeasure) ≤ _
  rw [integral_add (integrable_const _) (Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _)), integral_const_mul, integral_const]
  simpa using add_le_add (le_refl a) (mul_le_mul_of_nonneg_left
    (Failure.integral_sqrt_le f (fun z => (Failure.nonneg _).trans (hf z))
      (by positivity) hI) hb)

theorem lip_right [ShearLaws] (X Y Z : E (M ◇ V)) {r : ℝ}
    (hd : dist Y Z ≤ r) (A : PostMat (M ◇ V)) :
    P.leak X Y A ≤ P.leak X Z A + 2 * r := by
  refine (P.law.lip X Y X Z A).trans ?_
  rw [dist_self, max_eq_right dist_nonneg]
  gcongr

/-- Submean transfer with moving failed rows.
The analytic disk can be tested at cloud-dependent boundary points
limiting to an ordinary phase. Failures and alignment are taken
at that ordinary phase, so no regularity across the rims of the good sets
is needed. -/
theorem masked [ShearLaws] [HasHol E] (x y : E V)
    {B T τ ω : ℝ} (hb : 0 ≤ B) (hT : 0 ≤ T) (ht : 0 ≤ τ) (hw : 0 < ω)
    (h : ∀ j, (masks j).Success x y (fun z => run (MatrixIso.perm ((masks j).perm z)) x) B τ ω)
    (A : ∀ i, ℂ → Matrix (M i × V i) (M i × V i) ℂ)
    (ha : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (A i) (closedBall 0 1))
    (hn : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ 1) → Bound w (fun i => A i (t i)) 0)
    (s L ζ : ℝ)
    (rim : ∀ (t : ι → Circle) (z : Circle), Tendsto t w.U (𝓝 z) →
      loss P M x x s (align masks p z (fun i => A i (t i))) ≤
        L + (1000*ζ + 8*T*Real.sqrt (Failure.limit (fails masks p z)))) :
    loss P M x y s (fun i => A i 0) ≤ L + returnCost B T ζ τ ω := by
  obtain ⟨f,hc,hf⟩ := loops masks p P x y hb ht h
  obtain ⟨c,ch,cI⟩ := allowance masks p hw (fun j => (h j).1)
    (L + 1000*ζ + 2*τ) (2*B + 8*T) (by positivity)
  refine (lip_right P (E.cold M ⊠ x) _ _ hc (scale w (-s) (fun i => A i 0))).trans ?_
  suffices hm : P.leak (E.cold M ⊠ x) (wCenter f) (scale w (-s) (fun i => A i 0)) ≤
      ∫ z, c z ∂circleMeasure by
    unfold returnCost
    linarith only [hm,cI]
  rw [← wCenter_const (E.cold M ⊠ x)]
  refine P.law.major (A := M ◇ V)
    (fun i z => (exp (-s/w.temp i) : ℂ) • A i z)
    (ha.mono fun _ hi => analyticOnNhd_const.smul hi)
    (fun t ht => (hn t ht).moderate.scale (-s))
    _ _ c ?_
  intro t z hz
  refine (lip_right P (E.cold M ⊠ x) _ _ (hf z)
    (scale w (-s) (fun i => A i (t i)))).trans ?_
  rw [← align_loss masks p P x z s (hn (fun i => (t i : ℂ)) (by simp))]
  linarith only [rim t z hz, ch z]
