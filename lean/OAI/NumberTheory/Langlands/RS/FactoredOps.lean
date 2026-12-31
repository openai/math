module

public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.RS.Factored
public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.PureSB
import OAI.NumberTheory.Langlands.MGL.BasicMap
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-! Factored integrands. -/

public section

open Filter

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {F : Type} [Field F] [NumberField F] {m n : ℕ}

/-- To check normalization, it suffices to check eventual data on adelic arguments. -/
theorem eventually_of_eval {P : ∀ v : Place F, MGL n v.Comp → Prop}
    (h : ∀ g : MGL n (Adele F), ∀ᶠ v in cofinite, P v (eval v g)) :
    ∀ᶠ v : Place F in cofinite, ∀ x ∈ maxK n v.Comp, P v x := by
  classical
  have (v : Place F) : ∃ y ∈ maxK n v.Comp, P v y → ∀ x ∈ maxK n v.Comp, P v x := by
    by_cases h : ∀ x ∈ maxK n v.Comp, P v x
    · exact ⟨1, (maxK ..).one_mem, fun _ => h⟩
    · push Not at h
      obtain ⟨y, hy, hy'⟩ := h
      exact ⟨y, hy, fun h => (hy' h).elim⟩
  choose y hy hy' using this
  filter_upwards [h (assemble y (Eventually.of_forall hy))] with v hv
  exact hy' v (by rwa [eval_assemble] at hv)

variable {W : MGL n (Adele F) → ℂ} {w : ∀ v : Place F, MGL n v.Comp → ℂ} {c : ℂ}

theorem Factored.comp (hw : Factored W w c)
    {f : MGL m (Adele F) → MGL n (Adele F)}
    {p : ∀ v : Place F, MGL m v.Comp → MGL n v.Comp}
    (hf : ∀ v g, eval v (f g) = p v (eval v g))
    (hp : ∀ v, Continuous (p v)) :
    Factored (fun g => W (f g)) (fun v g => w v (p v g)) c where
  continuous v := (hw.continuous v).comp (hp v)
  normalized := eventually_of_eval (P := fun v x => w v (p v x) = 1)
    (fun g => by simpa only [hf] using hw.eventually (f g))
  eq g := by simp only [hw.eq, hf]

theorem Factored.mul {W' : MGL n (Adele F) → ℂ}
    {w' : ∀ v : Place F, MGL n v.Comp → ℂ} {c' : ℂ}
    (hw : Factored W w c) (hw' : Factored W' w' c') :
    Factored (fun g => W g * W' g) (fun v g => w v g * w' v g) (c * c') where
  continuous v := (hw.continuous v).mul (hw'.continuous v)
  normalized := by
    filter_upwards [hw.normalized, hw'.normalized] with _ h h' g hg
    rw [h g hg, h' g hg, mul_one]
  eq g := by
    rw [hw.eq, hw'.eq, mul_mul_mul_comm,
      finprod_mul_distrib (hw.eventually g) (hw'.eventually g)]

open scoped NNReal

private theorem mod_finprod {M : Type*} [CommMonoid M] (f : ℝ≥0ˣ →* M)
    (g : MGL n (Adele F)) :
    f (Idele.modulus F (det g)) =
      ∏ᶠ v : Place F, f (modulusUnits _ (det (eval v g))) := by
  have h := Idele.eventually_modulusUnits (det g)
  rw [Idele.modulus_apply, tprod_eq_finprod h, map_finprod _ h]
  refine finprod_congr (fun v => ?_)
  rw [eval, Matrix.GeneralLinearGroup.map_det]
  rfl

theorem detNorm_finprod (g : MGL n (Adele F)) :
    detNorm g = ∏ᶠ v : Place F, detNorm (eval v g) :=
  mod_finprod (M := ℝ)
    { toFun := fun x => x.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl } g

theorem nu_finprod (s : ℂ) (g : MGL n (Adele F)) :
    nu s g = ∏ᶠ v : Place F, nu s (eval v g) :=
  mod_finprod (M := ℂ)
    { toFun := fun x => ((x.val : ℝ) : ℂ) ^ s
      map_one' := by simp
      map_mul' := fun x y => by
        rw [Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg x.val.coe_nonneg y.val.coe_nonneg] } g

theorem factored_nu (s : ℂ) :
    Factored (F := F) (n := n) (nu s) (fun _ => nu s) 1 where
  continuous _ := continuous_nu s
  normalized := Eventually.of_forall (fun _ _ h => nu_of_mem_maxK h _)
  eq g := (nu_finprod s g).trans (one_mul _).symm

private theorem row_eq (v : Place F) (g : MGL n (Adele F)) :
    lastRow (eval v g) = Adele.vec v (lastRow g) := lastRow_map _ g

theorem factored_row {Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ}
    (hΦ : IsPureSB Φ) :
    Factored (fun g => Adele.tensor Φ (lastRow g)) (fun v g => Φ v (lastRow g)) 1 where
  continuous v := (hΦ.isLocalSB v).continuous.comp continuous_lastRow
  normalized := eventually_of_eval (P := fun v g => Φ v (lastRow g) = 1)
    (fun g => by simpa only [row_eq] using hΦ.eventually (lastRow g))
  eq g := by simp only [row_eq, Adele.tensor, tprod_eq_finprod (hΦ.eventually (lastRow g)), one_mul]

theorem Factored.embedUL (hw : Factored W w c) (h : m ≤ n) :
    Factored (fun g => W (embedUL h g)) (fun v g => w v (embedUL h g)) c := by
  refine hw.comp ?_ (fun _ => continuous_embedUL _)
  intro v g
  ext i j
  rw [val_eval_apply, embedUL_apply, embedUL_apply]
  split
  · rfl
  · rw [Matrix.one_apply, Matrix.one_apply]
    split <;> rfl

theorem Factored.bFn (b : Balanced)
    {W : MGL (b.rank m) (Adele F) → ℂ} {w : ∀ v : Place F, MGL (b.rank m) v.Comp → ℂ}
    {W' : MGL m (Adele F) → ℂ} {w' : ∀ v : Place F, MGL m v.Comp → ℂ} {c c' : ℂ}
    (hw : Factored W w c) (hw' : Factored W' w' c')
    {Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ} (hΦ : IsPureSB Φ) (s : ℂ) :
    Factored (bFn b W W' (Adele.tensor Φ) s)
      (fun v => bFn b (w v) (w' v) (Φ v) s) (c * c') := by
  cases b with
  | equal =>
    simpa only [mul_one] using!
      ((hw.mul hw').mul (factored_row hΦ)).mul (factored_nu s)
  | adj =>
    simpa only [mul_one] using!
      ((hw.embedUL (Nat.le_succ _)).mul hw').mul (factored_nu (s - 1/2))

end OAI.NumberTheory.Langlands.RS
