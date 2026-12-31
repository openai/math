module

public import OAI.NumberTheory.Langlands.Price.Jet
import OAI.NumberTheory.Langlands.Price.Schwarz
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Half-plane principle for velocities
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Filter Set Topology
open Complex (I)

variable {C : TriCat.{0}} {P : ℂ → Price C} {s : Set ℂ} {a b : ℂ → ℂ}

private def q (P : ℂ → Price C) (a b : ℂ → ℂ) (z : ℂ) (X : C) : ℂ :=
  a z * (P z).Z X + b z * jet P z X

public lemma holoOn_of_germ (f : ∀ z ∈ s, Germ P z) : HoloOn P s where
  continuousOn _ i := (f _ i).continuousAt.continuousWithinAt
  differentiableOn X _ i := ((f _ i).hasDeriv X).differentiableAt.differentiableWithinAt
  finite z i := by
    obtain ⟨u,m,h⟩ := f z i
    obtain ⟨V,g,e⟩ := h.finite z (mem_of_mem_nhds m)
    rw [nhdsWithin_eq_nhds.mpr m] at e
    exact ⟨V,g,e.filter_mono nhdsWithin_le_nhds⟩

private lemma diff (da : Differentiable ℂ a) (db : Differentiable ℂ b)
    {z} (g : Germ P z) (X : C) :
    DifferentiableAt ℂ (fun w => q P a b w X) z :=
  ((da z).mul (g.hasDeriv X).differentiableAt).add ((db z).mul (g.diffJet X))


private lemma jetGauge (f : ∀ z ∈ s, Germ P z)
    (da : Differentiable ℂ a) (db : Differentiable ℂ b) :
    Gauge P (fun z X => ‖q P a b z X‖) s where
  holo := holoOn_of_germ f
  expense _ i := ((f _ i).bddCombo ..).expense
  subadd _ i := cutSubadd_norm ((f _ i).bddCombo ..).charge
  supports z i :=
    ⟨s,mem_interior_iff_mem_nhds.mp i,fun X =>
      ⟨_,fun _ j => (diff da db (f _ j) X).differentiableWithinAt, rfl, fun _ _ => le_rfl⟩⟩
  varies z i ε e := by
    have g := f z i
    obtain ⟨K,k,j⟩ := g.jetBound
    obtain ⟨A,pa⟩ := exists_gt ‖a z‖
    obtain ⟨B,pb⟩ := exists_gt ‖b z‖
    have h := Germ.uniform (P := P) (q := q P a b)
      (g.eventually.mono (fun _ w => diff da db w)) (K := A*Real.exp 1 + B*K)
      (by
        filter_upwards [j, (da z).continuousAt.norm.tendsto.eventually_le_const pa,
          (db z).continuousAt.norm.tendsto.eventually_le_const pb,
          g.continuousAt.tendsto.eventually ((P z).eventually_close zero_lt_one)]
          with w v r t c
        intro X
        rw [add_mul,mul_assoc,mul_assoc]
        apply norm_add_le_of_le <;> rw [norm_mul]
        · exact mul_le_mul r (((P w).norm_Z_le_mass X).trans (c.mass X)) (norm_nonneg _)
            ((norm_nonneg _).trans r)
        · exact mul_le_mul t (v X) (norm_nonneg _) ((norm_nonneg _).trans t)) e
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with w l
    exact fun X => (abs_norm_sub_norm_le ..).trans (l X)

private lemma disk_principle (k : IsCompact s) (f : ∀ z ∈ s, Germ P z)
    (da : Differentiable ℂ a) (db : Differentiable ℂ b)
    {K : ℝ} (kp : 0 ≤ K)
    (h : ∀ z ∈ frontier s, ∀ v ∈ velocities P z, ‖a z + b z * v‖ ≤ K) :
    ∀ z ∈ s, ∀ v ∈ velocities P z, ‖a z + b z * v‖ ≤ K :=
  fun _ i => (f _ i).disk.mp ((jetGauge f da db).max_principle k kp
    (fun _ j => (f _ (k.isClosed.frontier_subset j)).disk.mpr (h _ j)) i)

/-- Half-plane constraints pass from the boundary, for holomorphic tests. -/
public lemma velocity_principle (k : IsCompact s) (f : ∀ z ∈ s, Germ P z)
    (da : Differentiable ℂ a) (db : Differentiable ℂ b)
    (h : ∀ z ∈ frontier s, ∀ v ∈ velocities P z, 0 ≤ (a z + b z * v).im) :
    ∀ z ∈ s, ∀ v ∈ velocities P z, 0 ≤ (a z + b z * v).im := by
  intro z i v m
  have g := jetGauge f da db
  obtain ⟨K,u⟩ := (k.image_of_continuousOn g.continuousOn).bddAbove
  have bnd w (j : w ∈ s) : ∀ v ∈ velocities P w, ‖a w + b w*v‖ ≤ K :=
    (f _ j).disk.mp ((g.expense w j).at_best (u ⟨_,j,rfl⟩))

  by_contra! neg
  obtain ⟨t,l⟩ := exists_gt (K^2 / (-(a z + b z * v).im))
  have tp := (div_nonneg (sq_nonneg K) (neg_nonneg.mpr neg.le)).trans l.le
  rw [div_lt_iff₀ (neg_pos.mpr neg)] at l
  have eq (x y : ℂ) :
      ‖x - t*I + y‖ ^ 2 = ‖x+y‖^2 - 2*t*(x+y).im + t^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  have sp : 0 ≤ K^2+t^2 := by positivity
  have d : ‖a z - t*I + b z*v‖ ≤ √(K^2+t^2) :=
    disk_principle k f (da.sub_const _) db (Real.sqrt_nonneg _) (fun w j u n => by
      apply Real.le_sqrt_of_sq_le
      rw [eq]
      linarith only [pow_le_pow_left₀ (norm_nonneg _)
        (bnd w (k.isClosed.frontier_subset j) u n) 2, mul_nonneg tp (h w j u n)])
      z i v m
  have e := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [eq,Real.sq_sqrt sp] at e
  linarith only [e,l,sq_nonneg ‖a z + b z*v‖,sq_nonneg K]

end OAI.NumberTheory.Langlands.Price
