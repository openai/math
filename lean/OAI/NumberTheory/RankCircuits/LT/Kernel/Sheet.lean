module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Floor
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Tape

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped Pointwise

/-- Kernel sheet (used for smooth amplitudes). -/
@[expose] def sheet (s : ℝ) (A : Amp G) : G → G → ℂ :=
  kernel s A.kernel

variable {A : Amp (GL2 (Ade K))}
variable (s)

lemma sheet_row (A : Amp G) (x : G) :
    Periodic s (sheet s A x) := by
  intro δ y
  simpa [sheet, kernel, mul_assoc] using (Equiv.mulRight δ).tsum_eq
    (fun γ => A.kernel (x⁻¹ * wall K s γ * y))

lemma sheet_col (A : Amp G) (y : G) :
    Periodic s (fun x => sheet s A x y) := by
  intro δ x
  simpa [sheet, kernel, mul_assoc] using (Equiv.mulLeft δ⁻¹).tsum_eq
    (fun γ => A.kernel (x⁻¹ * wall K s γ * y))

lemma sheet_star (h : A.Smooth) (x y : G) :
    sheet s (star A) x y = star (sheet s A y x) := by
  unfold sheet kernel
  rw [Amp.Has.kernel_eq h.has.star, tsum_star]
  simpa [mul_assoc] using (Equiv.inv (Latch K)).tsum_eq
    (fun γ => star (A.kernel (y⁻¹ * wall K s γ * x)))

variable [Fact (0 < s)]

variable (K)

lemma slab : FloorAt K s := @floorAt groundFloor K _ _ s Fact.out

lemma room_light : IsFiniteMeasure (room K s) := (slab K s).light
lemma room_open : (room K s).IsOpenPosMeasure := (slab K s).openPos

variable {K}

private lemma dom (A : Amp G) {T : Type} [TopologicalSpace T]
    {x y : T → G} (hx : Continuous x) (hy : Continuous y)
    (U : Set T) (hU : IsCompact U) :
    ∃ b, Summable b ∧ ∀ γ, ∀ t ∈ U,
      ‖A.kernel ((x t)⁻¹ * wall K s γ * y t)‖ ≤ b γ := by
  let C := wall K s ⁻¹' (x '' U * tsupport A.kernel * (y '' U)⁻¹)
  have hC : C.Finite := (slab K s).discrete
    (((hU.image hx).mul A.compact_kernel).mul (hU.image hy).inv)
  obtain ⟨b, hb⟩ := A.compact_kernel.exists_bound_of_continuous A.continuous_kernel
  refine ⟨C.indicator (fun _ => b),
    summable_of_hasFiniteSupport (hC.subset (fun γ h => by
      by_contra hn; exact h (Set.indicator_of_notMem hn _))),
    fun γ t ht => ?_⟩
  by_cases h : γ ∈ C
  · rw [Set.indicator_of_mem h]
    exact hb _
  rw [Set.indicator_of_notMem h, norm_le_zero_iff]
  by_contra hn
  refine h ⟨_, Set.mul_mem_mul ⟨t,ht,rfl⟩ (subset_tsupport _ hn),
    _, Set.inv_mem_inv.mpr ⟨t,ht,rfl⟩, ?_⟩
  beta_reduce
  group

lemma continuous_sheet_pair (A : Amp G) :
    Continuous (fun p : G × G => sheet s A p.1 p.2) :=
  Amp.continuous_tsum_of_compact_dom (fun _ => by fun_prop)
    (dom s A continuous_fst continuous_snd)

lemma continuous_sheet (A : Amp G) {T : Type*} [TopologicalSpace T]
    {x y : T → G} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => sheet s A (x t) (y t)) :=
  (continuous_sheet_pair s A).comp (hx.prodMk hy)

lemma sheet_left (h : A.Smooth) (B : Amp G) (x y : G) :
    sheet s (B*A) x y = B (fun g => sheet s A (x*g) y) := by
  unfold sheet kernel
  have d := dom s A (show Continuous (fun g => x * g) from by fun_prop)
    (continuous_const (y := y))
  rw [Amp.Has.kernel_eq (h.has.mul_left B), B.eval_tsum (fun _ => by fun_prop) d]
  simp [mul_assoc]

lemma sheet_right (h : A.Smooth) (B : Amp G) (x y : G) :
    sheet s (A*B) x y = B (fun g => sheet s A x (y*g⁻¹)) := by
  unfold sheet kernel
  have d := dom s A (continuous_const (y := x))
    (show Continuous (fun g => y * g⁻¹) from by fun_prop)
  rw [Amp.Has.kernel_eq (h.has.mul_right B), B.eval_tsum (fun _ => by fun_prop) d]
  simp [mul_assoc]

lemma sheet_acts (h : A.Smooth) {f : G → ℂ} (hc : Continuous f) (hp : Periodic s f) (x : G) :
    (∫ y, sheet s A x y * f y ∂room K s) = A.act f x := by
  let F (y : G) := A.kernel (x⁻¹ * y) * f y
  have c : Continuous F := by unfold F; fun_prop
  have k : HasCompactSupport F := (A.compact_kernel.comp_homeomorph
    (Homeomorph.mulLeft x⁻¹)).mul_right
  have periodize y : (∑' γ, F (wall K s γ * y)) = sheet s A x y * f y := by
    unfold Periodic at hp
    simp only [F, hp, tsum_mul_right, sheet, kernel, mul_assoc]
  simp_rw [← periodize]
  rw [((slab K s).unfolds c k).2, ← integral_mul_left_eq_self F x, Amp.act_eq,
    h.has.eval (by fun_prop)]
  simp [F]

lemma sheet_product {B : Amp G} (h : A.Smooth) (b : B.Smooth) (x y : G) :
    sheet s (A*B) x y = ∫ t, sheet s A x t * sheet s B t y ∂room K s := by
  rw [sheet_left s b]
  exact (sheet_acts s h (continuous_sheet s B continuous_id continuous_const)
    (sheet_col s B y) x).symm

end OAI.NumberTheory.RankCircuits.LT.Kernel
