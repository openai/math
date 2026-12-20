module
public import OAI.NumberTheory.ShaFiniteness.Op.Complete
public import OAI.NumberTheory.RankCircuits.Analytic.Box
public import OAI.NumberTheory.RankCircuits.Square.RowHt

/-!
# Many short kernel vectors by box counting
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Op.Short
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

open Matrix Module Real Classical

variable {K S : Type} [Field K] [NumberField K] [Fintype S]

variable (K) in
def box (c : ℝ) : Finset K := (HR.ball 0 (exp c)).map (⟨Subtype.val, Subtype.val_injective⟩ : (NumberField.RingOfIntegers K) ↪ K)

theorem box_bounds {c : ℝ} {x : K} (h : x ∈ box K c) :
    IsIntegral ℤ x ∧ ∀ v : Arch K, ‖v x‖ ≤ exp c / 2 := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
  rw [HR.mem_ball] at hx
  simp only [Pi.zero_apply, sub_zero] at hx
  exact ⟨x.property, fun v => norm_le_har (hx v) (hx _)⟩

theorem mem_box {c : ℝ} {x : K}
    (h : IsIntegral ℤ x) (k : ∀ v : Arch K, ‖v x‖ ≤ exp c / 4) :
    x ∈ box K c :=
  Finset.mem_map.mpr ⟨⟨x,h⟩, HR.mem_ball.mpr fun v => by
    rw [Pi.zero_apply, sub_zero]
    exact (abs_hart_le v x).trans (by linarith [k v]), rfl⟩

theorem zero_mem_box (c : ℝ) : (0 : K) ∈ box K c :=
  mem_box isIntegral_zero (fun _ => by simp; positivity)

theorem card_box_pos (c : ℝ) : 0 < ((box K c).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,zero_mem_box c⟩)

theorem card_box {c : ℝ} (hc : 4 * HR.rad K ≤ c) :
    (finrank ℚ K : ℝ) * (c - rdLog K / 2 - 1) ≤ log (box K c).card ∧
    log (box K c).card ≤ (finrank ℚ K : ℝ) * (c - rdLog K / 2 + 1) := by
  rw [box, Finset.card_map]
  have h : 4 * HR.rad K ≤ exp c := by linarith [add_one_le_exp c]
  have := abs_le.mp ((HR.ball_exp 0 c h).2.trans (mul_le_mul_of_nonneg_left
    ((div_le_one (exp_pos _)).mpr h) (deg_cast_pos K).le))
  constructor <;> linarith

variable (A : Matrix S S K) (c : ℝ)

theorem image_box (ok : Square.Integral A)
    {x : S → K} (h : ∀ i, x i ∈ box K c) (i : S) :
    (A *ᵥ x) i ∈ box K (rowHt A + c + 1) := by
  rw [mulVec, dotProduct]
  refine mem_box (IsIntegral.sum _ fun j _ => (ok i j).mul (box_bounds (h j)).1)
    (fun v => ?_)
  rw [map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_mul,norm_mul]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    ((box_bounds (h j)).2 v) (norm_nonneg _)).trans ?_
  rw [←Finset.sum_mul, exp_add,exp_add]
  refine (mul_le_mul_of_nonneg_right (le_rowHt A v i) (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1)
    (mul_nonneg (exp_pos (rowHt A)).le (exp_pos c).le)]

def short : Set (S → K) :=
  {x | A *ᵥ x = 0 ∧ ∀ i, IsIntegral ℤ (x i) ∧ ∀ v : Arch K, ‖v (x i)‖ ≤ exp c}

def size := finrank K (Submodule.span K (short A c))

theorem card_le (ok : Square.Integral A) :
    (box K c).card ^ Fintype.card S ≤
    (box K (rowHt A+c+1)).card ^ A.rank * (box K c).card ^ size A c := by
  obtain ⟨I,ci,ti⟩ := exists_coords A.mulVecLin.range
  obtain ⟨J,cj,tj⟩ := exists_coords (Submodule.span K (short A c))
  let f (x : S → box K c) := (fun i : I => (⟨_, image_box A c ok (fun i => (x i).property) i⟩ :
    box K (rowHt A+c+1)), fun i : J => x i)
  have hf : Function.Injective f := by
    intro x y e
    let z := (fun i => (x i).val) - (fun i => (y i).val)
    have hz : z ∈ short A c := by
      refine ⟨ti _ ⟨z,rfl⟩ (fun i hi => ?_), fun i => ?_⟩
      · dsimp [z]; rw [ mulVec_sub, Pi.sub_apply, sub_eq_zero]
        exact congrArg Subtype.val (congrFun (congrArg Prod.fst e) ⟨i,hi⟩)
      · have a := box_bounds (x i).property
        have b := box_bounds (y i).property
        refine ⟨a.1.sub b.1, fun v => ?_⟩
        dsimp [z]
        rw [map_sub]
        exact (norm_sub_le ..).trans (by linarith [a.2 v,b.2 v])
    have zz : z = 0 := by
      apply tj z (Submodule.subset_span hz)
      intro i hi
      exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun (congrArg Prod.snd e) ⟨i,hi⟩))
    funext i; exact Subtype.ext (congrFun (sub_eq_zero.mp zz) i)
  simpa only [Fintype.card_prod,Fintype.card_fun,ci,cj,Fintype.card_coe] using!
    Fintype.card_le_of_injective _ hf

theorem size_bound (ok : Square.Integral A) (hc : 4 * HR.rad K ≤ c) :
    (Fintype.card S - A.rank - size A c : ℝ) * (c - rdLog K/2 - 1) ≤
      A.rank * (rowHt A + 3) := by
  have nat := (Nat.cast_le (α := ℝ)).mpr (card_le A c ok)
  push_cast at nat
  have h := log_le_log (pow_pos (card_box_pos c) _) nat
  rw [log_mul (pow_ne_zero _ (card_box_pos _).ne') (pow_ne_zero _ (card_box_pos _).ne'),
    log_pow, log_pow, log_pow] at h
  have size_le : size A c ≤ Fintype.card S := by
    simpa [size] using (Submodule.finrank_le (Submodule.span K (short A c)))
  apply le_of_mul_le_mul_left _ (deg_cast_pos K)
  have hc' : 4 * HR.rad K ≤ rowHt A+c+1 := by linarith [rowHt_nonneg A]
  linarith [mul_le_mul_of_nonneg_left (card_box hc).1
              (sub_nonneg.mpr (Nat.cast_le.mpr size_le)),
            mul_le_mul_of_nonneg_left (card_box hc').2 (Nat.cast_nonneg (α := ℝ) A.rank)]

theorem exists_short (ok : Square.Integral A) (hc : 4 * HR.rad K ≤ c)
    {ε : ℝ} (hpos : 0 < c - rdLog K/2 - 1)
    (h : rowHt A + 3 ≤ ε * (c - rdLog K/2 - 1)) :
    ∃ B : Matrix S S K, A*B = 0 ∧ Square.Integral B ∧
      (∀ i j (v : Arch K), ‖v (B i j)‖ ≤ exp c) ∧
      (1-ε) * Fintype.card S ≤ (A.rank + B.rank : ℝ) := by
  have hz : 0 ∈ short A c :=
    ⟨mulVec_zero _, fun i => ⟨isIntegral_zero, fun v => by simpa using (exp_pos c).le⟩⟩
  obtain ⟨B,col,eq⟩ := exists_matrix _ hz
  refine ⟨B, ?_, fun i j => ((col j).2 i).1, fun i j => ((col j).2 i).2, ?_⟩
  · ext i j; exact congrFun (col j).1 i
  · have k := (size_bound A c ok hc).trans
      (mul_le_mul (Nat.cast_le.mpr A.rank_le_card_width) h
        (by linarith [rowHt_nonneg A]) (by positivity))
    change B.rank = size A c at eq
    rw [eq]
    apply le_of_mul_le_mul_right _ hpos
    linarith

end OAI.NumberTheory.ShaFiniteness.Op.Short
