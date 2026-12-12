module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CenteredExponentialWalk
public import OAI.Analysis.MatrixBoosts
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.LinearAction

/-!
# Centered matrix walks on microstates

The action of invertible matrices yields a centered one-step motion and
its finite iterates. The centered exponential heatWalk limit gives the heat
semigroup and a product formula for matrix generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis Schanuel Schanuel.Microstates
open CAT Filter Topology
open scoped Matrix.Norms.Operator

section
variable {ι : Type}

lemma hermitianDirections_add (A B : Matrix ι ι ℂ) :
    hermitianDirections (A+B) = hermitianDirections A + hermitianDirections B := by
  apply Prod.ext
  · exact (congrArg (A+B+·) (star_add A B)).trans (add_add_add_comm ..)
  · simp only [hermitianDirections, smul_add, star_add, Prod.snd_add]
    abel

lemma hermitianDirections_zero : hermitianDirections (0 : Matrix ι ι ℂ) = 0 := by simp [hermitianDirections]

lemma hermitianDirections_sub (A B : Matrix ι ι ℂ) :
    hermitianDirections (A-B) = hermitianDirections A - hermitianDirections B := by
  rw [eq_sub_iff_add_eq, ← hermitianDirections_add, sub_add_cancel]

lemma hermitianDirections_smul (r : ℝ) (A : Matrix ι ι ℂ) :
    hermitianDirections (r • A) = r • hermitianDirections A := by
  apply Prod.ext
  · simp [hermitianDirections, smul_add]
  · simp [hermitianDirections, smul_comm Complex.I r, smul_add]

end

variable (d : Microstates) (ι : Type) [StateSpace.Facts] [Microstates.Ready] [Microstates.GLAction]
  [Fintype ι] [DecidableEq ι]

def microstateUnitAction : IsometricUnitAction (Matrix ι ι ℂ) (d.Pad ι) where
  act g := d.gl g.val
  one_act := d.gl_one
  mul_act g h := d.gl_mul (.units g) (.units h)
  dist_act g := d.dist_gl (.units g)
  continuous_act := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact d.tendsto_gl (.units p.1) ((Units.continuous_val.comp continuous_fst).tendsto p)
      (continuous_snd.tendsto p)

lemma microstateUnitAction_compatible : (microstateUnitAction d ι).Compatible where
  wMap g := d.wMap_gl (.units g)
  rotate := wCenter_rotate

variable {d} {ι}

/-- One step. Center of the boundary data given by `circularExponential`; see
`heatStep_eq`, `heatStep_eq_wCenter`. -/
def heatStep (A : Matrix ι ι ℂ) (δ : ℝ) : d.Pad ι → d.Pad ι :=
  (microstateUnitAction d ι).centeredStep (hermitianDirections A) δ

/-- n-fold iterate. -/
def heatWalk (A : Matrix ι ι ℂ) (δ : ℝ) (n : ℕ) : d.Pad ι → d.Pad ι :=
  (heatStep A δ)^[n]

/-- Limiting heat diffusion (the identity at negative time). -/
def heat (A : Matrix ι ι ℂ) (t : ℝ) : d.Pad ι → d.Pad ι :=
  (microstateUnitAction d ι).diffusion (hermitianDirections A) t

variable (A : Matrix ι ι ℂ)

def heatLoop (δ : ℝ) (x : d.Pad ι) : C(Circle, d.Pad ι) :=
  (microstateUnitAction d ι).exponentialLoop (hermitianDirections A) δ x

lemma heatStep_eq_wCenter (δ) (x : d.Pad ι) :
    heatStep A δ x = wCenter (heatLoop A δ x) := rfl

lemma heatLoop_apply (δ) (x : d.Pad ι) (ζ) :
    heatLoop A δ x ζ = d.gl (circularExponential A δ ζ).val x := by
  rw [val_circularExponential_directions]; rfl

lemma heatStep_eq (δ) (x : d.Pad ι) (u : C(Circle, d.Pad ι))
    (h : ∀ ζ, u ζ = d.gl (circularExponential A δ ζ).val x) :
    heatStep A δ x = wCenter u := by
  rw [heatStep_eq_wCenter]
  exact congrArg _ (ContinuousMap.ext fun ζ => by rw [heatLoop_apply, h])

lemma heatStep_neg (δ) (x : d.Pad ι) :
    heatStep A (-δ) x = heatStep A δ x :=
  congrFun ((microstateUnitAction d ι).centeredStep_neg (microstateUnitAction_compatible ..) (hermitianDirections A) δ) x

lemma heatStep_zero (x : d.Pad ι) : heatStep A 0 x = x :=
  (microstateUnitAction d ι).centeredStep_zero _ x

lemma zero_heatStep (δ) (x : d.Pad ι) : heatStep 0 δ x = x := by
  rw [heatStep, hermitianDirections_zero, IsometricUnitAction.zero_centeredStep]

lemma heatStep_smul (r : ℝ) (δ) (x : d.Pad ι) :
    heatStep (r • A) δ x = heatStep A (r*δ) x := by
  unfold heatStep
  rw [hermitianDirections_smul, IsometricUnitAction.centeredStep_smul]

lemma lipschitz_heatStep (δ) : LipschitzWith 1 (heatStep (d := d) A δ) :=
  (microstateUnitAction d ι).lipschitz_centeredStep _ _

lemma heatWalk_zero (δ) (x : d.Pad ι) : heatWalk A δ 0 x = x := rfl

lemma heatWalk_succ (δ) (n) (x : d.Pad ι) :
    heatWalk A δ (n+1) x = heatStep A δ (heatWalk A δ n x) :=
  Function.iterate_succ_apply' (heatStep A δ) n x

lemma lipschitz_heatWalk (δ) (n) : LipschitzWith 1 (heatWalk (d := d) A δ n) := by
  simpa [heatWalk] using (lipschitz_heatStep (d := d) A δ).iterate n

lemma dist_heatStep_le (δ) (x y : d.Pad ι) :
    dist (heatStep A δ x) (heatStep A δ y) ≤ dist x y := by
  simpa using (lipschitz_heatStep A δ).dist_le_mul x y

lemma dist_heatWalk_le (δ) (n) (x y : d.Pad ι) :
    dist (heatWalk A δ n x) (heatWalk A δ n y) ≤ dist x y := by
  simpa using (lipschitz_heatWalk A δ n).dist_le_mul x y

lemma heat_max (t) (x : d.Pad ι) :
    heat A (max t 0) x = heat A t x :=
  congrFun ((microstateUnitAction d ι).diffusion_max (hermitianDirections A) t) x

variable [HasExponentialWalkLimit]

private lemma heat_limitLaws : (microstateUnitAction d ι).LimitLaws :=
  HasExponentialWalkLimit.laws (microstateUnitAction_compatible ..)

lemma tendsto_heatWalk {t : ℝ} (ht : 0 ≤ t) (x : d.Pad ι)
    {Y : Type*} {l : Filter Y} {δ : Y → ℝ} {n : Y → ℕ}
    (hd : Tendsto δ l (𝓝 0)) (hl : Tendsto (fun y => n y * δ y ^ 2) l (𝓝 t)) :
    Tendsto (fun y => heatWalk A (δ y) (n y) x) l (𝓝 (heat A t x)) := by
  have h := (heat_limitLaws.tendsto_iterate_centeredStep (hermitianDirections A) ht x).comp (tendsto_diffusionScaling hd hl)
  exact h

lemma tendsto_heatWalk_sqrt {t : ℝ} (ht : 0 ≤ t) (x : d.Pad ι) :
    Tendsto (fun n : ℕ => heatWalk A √(t/n) n x) atTop (𝓝 (heat A t x)) :=
  heat_limitLaws.tendsto_sqrt (hermitianDirections A) ht x

lemma lipschitz_heat (t) : LipschitzWith 1 (heat (d := d) A t) :=
  heat_limitLaws.lipschitz (hermitianDirections A) t

lemma dist_heat_le (t) (x y : d.Pad ι) :
    dist (heat A t x) (heat A t y) ≤ dist x y := by
  simpa using (lipschitz_heat A t).dist_le_mul x y

lemma continuous_heat : Continuous (Function.uncurry (heat (d := d) A)) :=
  heat_limitLaws.continuous (hermitianDirections A)

lemma continuous_heat_time (x : d.Pad ι) : Continuous (fun t => heat A t x) :=
  heat_limitLaws.continuous_time (hermitianDirections A) x

lemma heat_zero (x : d.Pad ι) : heat A 0 x = x :=
  heat_limitLaws.diffusion_zero (hermitianDirections A) x

lemma heat_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : d.Pad ι) :
    heat A (s + t) x = heat A s (heat A t x) :=
  heat_limitLaws.add (hermitianDirections A) hs ht x

lemma zero_heat (t) (x : d.Pad ι) : heat 0 t x = x := by
  rw [heat, hermitianDirections_zero]
  exact heat_limitLaws.zero_diffusion t x

lemma heat_smul (r : ℝ) (t) (x : d.Pad ι) :
    heat (r • A) t x = heat A (r^2 * t) x := by
  unfold heat
  rw [hermitianDirections_smul]
  exact congrFun (heat_limitLaws.diffusion_smul (hermitianDirections A) r t) x

lemma tendsto_trotter (B : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) {x : d.Pad ι}
    (hx : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      heat (A-B) a (heat (A+B) b x) = heat (A+B) (a+b) x) :
    Tendsto (fun n : ℕ => (heat A (t/n) ∘ heat B (t/n))^[n] x)
      atTop (𝓝 (heat (A+B) t x)) := by
  simp only [heat, hermitianDirections_add, hermitianDirections_sub] at hx ⊢
  exact heat_limitLaws.tendsto_trotter _ _ ht hx

end OAI.NumberTheory.Transcendence.IteratedPeriods
