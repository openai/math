module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Grid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

open GL2

structure Surface (C : Carpet K s) where
  u : (Bin K s)ˣ
  safe (x : C.grid) : 1 + u.val • x.val ∈ Set.range mat
  clip : C.Clip u.val

lemma eventually_surface (C : Carpet K s) :
    ∀ᶠ b in 𝓝 (0 : Bin K s), IsUnit b → ∃ S : Surface C, S.u.val = b := by
  have h : ∀ᶠ b in 𝓝 (0 : Bin K s), ∀ x : C.grid, 1 + b • x.val ∈ Set.range mat := by
    apply eventual_all
    intro x
    rw [← nhds_prod_eq]
    have hc : Continuous (fun z : Bin K s × C.grid => 1 + z.1 • z.2.val) := by fun_prop
    apply hc.tendsto (0,x)
    exact openEmbedding_mat.isOpen_range.mem_nhds ⟨1, by simp⟩
  filter_upwards [h,C.eventually_clip] with b safe clip hb
  exact ⟨⟨hb.unit, safe, clip⟩, rfl⟩

namespace Surface

variable {C : Carpet K s} (S : Surface C)

@[no_expose] def row (x : C.grid) : GL2 (Bin K s) :=
  (S.safe x).choose

lemma mat_row (x : C.grid) : mat (S.row x) = 1 + S.u.val • x.val :=
  (S.safe x).choose_spec

@[fun_prop] lemma continuous_row : Continuous S.row := by
  rw [openEmbedding_mat.isInducing.continuous_iff]
  simp only [Function.comp_def, mat_row]
  fun_prop

def col (x y : C.grid) : C.grid := x + y + S.clip.times x y

@[fun_prop] lemma continuous_col :
    Continuous (fun z : C.grid × C.grid => S.col z.1 z.2) := by
  unfold col; fun_prop

lemma tilt_col {X : Type*} [AddCommGroup X] {f g F G : X → C.grid}
    (hf : Tilt (pitch s) f F) (hg : Tilt (pitch s) g G) :
    Tilt (pitch s) (fun x => S.col (f x) (g x)) (fun x => F x + G x) :=
  ((hf.add hg).add (S.clip.tilt hf hg)).change_linear fun _ => add_zero _

lemma flat_col (x : C.grid) {f : C.grid → ℂ} (hf : Continuous f) :
    flat C.grid (fun y => f (S.col x y)) = flat C.grid f :=
  (S.tilt_col (Tilt.const x) Tilt.ident).eval C.contract (by fun_prop)
    (fun y => ⟨y, zero_add _⟩) hf

lemma row_col (x y : C.grid) : S.row (S.col x y) = S.row x * S.row y := by
  apply mat_injective
  simp [map_mul,mat_row,col,Carpet.Clip.val_times]
  rw [mul_add,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm]
  simp only [add_assoc]

def χ (x : C.grid) : ℂ := Bin.ψ ((S.u⁻¹).val * x.val 0 1)

@[fun_prop] lemma continuous_χ : Continuous S.χ := by
  exact Bin.continuous_ψ.comp (continuous_const.mul (continuous_subtype_val.matrix_elem _ _))

lemma norm_χ (x : C.grid) : ‖S.χ x‖ = 1 := Bin.norm_ψ _

lemma χ_add (x y : C.grid) : S.χ (x+y) = S.χ x * S.χ y := by
  simp [χ, mul_add, AddChar.map_add_eq_mul]

lemma χ_times (x y : C.grid) : S.χ (S.clip.times x y) = 1 := by
  rw [χ, Carpet.Clip.val_times, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    Units.inv_mul, one_mul, Matrix.mul_apply, Fin.sum_univ_two, AddChar.map_add_eq_mul]
  have h1 := (C.dual _).mp (show _ ∈ C.warp from C.entry x 0 0) _ (C.entry y 0 1)
  have h2 := (C.dual _).mp (show _ ∈ C.warp from C.entry y 1 1) _ (C.entry x 0 1)
  rw [h1, one_mul, mul_comm, h2]

lemma χ_col (x y : C.grid) : S.χ (S.col x y) = S.χ x * S.χ y := by
  rw [col,χ_add,χ_add,χ_times,mul_one]

def shift : GL2 (Bin K s) := diagA (S.u * S.u)

/-- The stretched chart. -/
def chart (x : C.grid) : GL2 (Bin K s) :=
  S.shift⁻¹ * S.row x * S.shift

lemma chart_col (x y : C.grid) : S.chart (S.col x y) = S.chart x * S.chart y := by
  simp only [chart,row_col,mul_assoc,mul_inv_cancel_left]

@[fun_prop] lemma continuous_chart : Continuous S.chart := by
  unfold chart; fun_prop

lemma chart_entries (x : C.grid) :
    (S.chart x).a = 1 + S.u.val * x.val 0 0 ∧
    (S.chart x).b = (S.u⁻¹).val * x.val 0 1 ∧
    (S.chart x).c = S.u.val ^ 3 * x.val 1 0 ∧
    (S.chart x).d = 1 + S.u.val * x.val 1 1 := by
  simp only [chart,shift, ← map_inv, mul_a, mul_b, mul_c, mul_d, diagA_a, diagA_b,
    diagA_c, diagA_d, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  simp only [← mat_00, ← mat_01, ← mat_10, ← mat_11, mat_row,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [mul_right_comm, Units.inv_mul, one_mul]; rfl
  · simp [mul_assoc]
  · simp
    ring

lemma χ_chart (x : C.grid) : S.χ x = Bin.ψ (S.chart x).b := by
  rw [(S.chart_entries x).2.1]; rfl

lemma covers :
    ∀ᶠ g in 𝓝 (1 : GL2 (Bin K s)), ∃ x, S.chart x = g ∧ S.χ x = 1 := by
  let q (g : GL2 (Bin K s)) := (S.u⁻¹).val • (mat (S.shift * g * S.shift⁻¹) - 1)
  have h : Tendsto q (𝓝 1) (𝓝 0) := by
    have hc : Continuous q := by unfold q; fun_prop
    have := hc.tendsto 1
    simpa only [q, mul_one, mul_inv_cancel, map_one, sub_self, smul_zero] using this
  have hb := (continuous_b (R := Bin K s)).tendsto 1
  rw [one_b] at hb
  filter_upwards [h C.nhd_grid, hb (Metric.closedBall_mem_nhds _ zero_lt_one)] with g hg b
  let x : C.grid := ⟨q g,hg⟩
  have he : S.row x = S.shift * g * S.shift⁻¹ := by
    apply mat_injective
    rw [mat_row]
    unfold x q
    rw [← mul_smul, Units.mul_inv, one_smul, add_sub_cancel]
  have e : S.chart x = g := by simp [chart, he, mul_assoc]
  exact ⟨x, e, by rw [χ_chart,e]; exact Bin.ψ_small (by simpa using b)⟩

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
