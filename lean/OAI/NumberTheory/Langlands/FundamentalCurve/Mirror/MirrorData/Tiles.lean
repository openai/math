module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Facets

/-!
# Copy counts and area rounding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random
open Filter Topology
open scoped NNReal

variable {T L K V : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L]


/-- Plot unit count. -/
def tiles (n : ℕ) : ℕ := n^2

theorem cast_tiles (n : ℕ) : (tiles n : ℝ) = (n : ℝ)^2 := by
  simp [tiles]

/-- Overall width. -/
def width (B n : ℕ) : ℤ := (tiles n : ℤ) * B

theorem cast_width (B n : ℕ) : (width B n : ℝ) = tiles n * (B : ℝ) := by
  simp [width]

variable {ι : Type} (s : ι → ℝ≥0) (n : ℕ)

/-- Assign to copies. -/
def copies {R : Type} (f : ι → R) : Charge s n → R :=
  fun j => f j.1

/-- Rate after floor. -/
def pack (i : ι) : ℝ≥0 :=
  (⌊(s i : ℝ) * (n : ℝ)^2⌋₊ : ℝ≥0)/(tiles n : ℝ≥0)

theorem tiles_tendsto : Tendsto (fun n => (tiles n : ℝ)) atTop atTop := by
  simp only [cast_tiles]
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop


theorem pack_tendsto : Tendsto (pack s) atTop (𝓝 s) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have lim : Tendsto (fun n => (s i : ℝ) - 1/(tiles n : ℝ)) atTop (𝓝 (s i : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (s i : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tiles_tendsto)
  apply NNReal.tendsto_coe.mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [tiles_tendsto.eventually (eventually_gt_atTop 0)] with n hn
    rw [pack, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, ← cast_tiles]
  · rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    exact (Nat.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hn).mpr (Nat.floor_le (by positivity))

variable [Fintype ι]

theorem count_pack (hn : 0 < (tiles n : ℝ)) (f : ι → ℝ) :
    (∑ j : Charge s n, f j.1) = ∑ i, (tiles n : ℝ) * pack s n i * f i := by
  simp [Charge, Fintype.sum_sigma, pack, mul_div_cancel₀ _ hn.ne']


theorem count_le (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ j : Charge s n, f j.1) ≤ (tiles n : ℝ) * ∑ i, (s i : ℝ) * f i := by
  simp only [Charge, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_comm _ (s i : ℝ), cast_tiles]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (hf i)

theorem card_le :
    (Fintype.card (Charge s n) : ℝ) ≤ tiles n * load s := by
  simpa [load] using count_le s n (fun _ => 1) (fun _ => zero_le_one)

theorem load_nonneg : 0 ≤ load s := Finset.sum_nonneg fun i _ => (s i).2

variable (r : ι → ℤ)

theorem vertices_le (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ v : Vertex (copies s n r) 0, f v.1.1) ≤
      (tiles n : ℝ) * ∑ i, (rear s r i : ℝ) * f i := by
  rw [sum_vertex (copies s n r) 0 (fun j => f j.1)]
  simpa [copies, coe_rear, mul_assoc] using count_le s n (fun i => (r i : ℝ)^2 * f i)
    (fun i => mul_nonneg (sq_nonneg _) (hf i))

theorem card_vertices_le :
    (Fintype.card (Vertex (copies s n r) 0) : ℝ) ≤ tiles n * load (rear s r) := by
  simpa [load] using vertices_le s n r (fun _ => 1) (fun _ => zero_le_one)

def slant : ℝ := ∑ i, (s i : ℝ) * |(r i : ℝ)|

theorem slant_bound :
    |∑ j, ((copies s n r j : ℤ) : ℝ)| ≤ tiles n * slant s r :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (count_le s n (fun i => |(r i : ℝ)|) (fun _ => abs_nonneg _))

theorem admissible {C : ℤ} {B H : ℕ} (hB : slant s r + C ≤ (B : ℝ))
    (hH : slant s r + C ≤ (H : ℝ)) :
    let w := Twist.graphs (width B n) (width H n) (copies s n r)
    |w.d| + C * (n : ℤ)^2 ≤ w.c ∧ |w.d| + C * (n : ℤ)^2 ≤ w.e := by
  dsimp [Twist.graphs]
  rw [abs_neg]
  have aux (P : ℕ) (hp : slant s r + C ≤ (P : ℝ)) :
      |∑ j, copies s n r j| + C * (n : ℤ)^2 ≤ width P n := by
    rw [← Int.cast_le (R := ℝ), cast_width]
    push_cast
    rw [← congrArg ((C : ℝ) * ·) (cast_tiles n)]
    linarith only [slant_bound s n r,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) (tiles n))]
  exact ⟨(aux B hB).trans (le_add_of_nonneg_right (by positivity)),
    (aux H hH).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))⟩

variable [AddCommGroup V] (M : MirrorData L V) (x y : V) (F : ι → L) (B H : ℕ)

theorem rounded {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (tiles n : ℝ)^2 * (M.area x y B H s r F - δ) ≤
      M.target x y (tiles n) (width B n) (width H n) (copies s n r) (copies s n F) -
        Fintype.card (Charge s n) * rk (⊤ : L) := by
  let A (t) := M.area x y B H t r F
  have lim : Tendsto (fun n => A (pack s n)) atTop (𝓝 (A s)) :=
    (M.continuous_area x y B H r F).continuousAt.tendsto.comp (pack_tendsto s)
  filter_upwards [lim.eventually (lt_mem_nhds (show A s - δ/2 < A s by linarith)),
    tiles_tendsto.eventually (eventually_gt_atTop 0),
    tiles_tendsto.eventually (eventually_ge_atTop (load s * rk (⊤ : L) / (δ/2)))]
    with n close hn big
  have eq : M.target x y (tiles n) (width B n) (width H n)
      (copies s n r) (copies s n F) =
      (tiles n : ℝ)^2 * A (pack s n) :=
    M.target_scale x y _ _ _ B H (cast_width ..) (cast_width ..)
      (pack s n) r F _ (count_pack s n hn)
  have err := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (half_pos hδ)).mp big) hn.le
  rw [eq]
  change _ * (A s - δ) ≤ _
  linarith only [err,
    mul_le_mul_of_nonneg_right (card_le s n) (rk_nonneg (⊤ : L)),
    mul_le_mul_of_nonneg_left (le_of_lt close) (sq_nonneg (tiles n : ℝ))]

variable {s} {U : Filter (Draw T s)}

theorem on_draw (hu : Sampling s U) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ d in U, P d.n := by
  rw [← hu.map, eventually_map] at h
  exact h

theorem exists_draw (hu : Sampling s U) {P : Draw T s → Prop}
    (h : ∀ᶠ d in U, P d) :
    ∀ᶠ n in atTop, ∃ b, P ⟨n,b⟩ := by
  rw [← hu.map, eventually_map]
  exact h.mono fun d hd => ⟨d.pos,hd⟩

private def knot (hr : RootCounts T) {J : Type} (p : J → ℤ) (i j k : J) :
    Wall J T where
  bad b := Triple p b i j k
  sparse := by
    refine ⟨k,(p i - p j).natAbs^2, ?_⟩
    intro x S h
    apply triple_sparse p x hr i j k
    exact fun t ht => ⟨Random.set x k t, fun u hu => by simp [Random.set,hu], by simp [Random.set], h t ht⟩

theorem untangled (hu : Sampling s U) (hr : RootCounts T) :
    ∀ᶠ d in U, ∀ i, Untangled (copies s d.n r) d.pos (r i.1) (d.pos i) := by
  classical
  let w (n) := Finset.univ.image fun ijk : Charge s n × Charge s n × Charge s n =>
    knot hr (copies s n r) ijk.1 ijk.2.1 ijk.2.2
  filter_upwards [hu.avoids w] with d h i
  refine untangled_of_no_triple _ _ (fun j k l => ?_) i
  apply h (knot hr _ j k l)
  exact Finset.mem_image.mpr ⟨(j,k,l), by simp, rfl⟩

theorem enough_slots {B : ℕ} {c : ℝ} (hc : c + load s + 1 ≤ B)
    (hn : 1 ≤ (tiles n : ℝ)) :
    tiles n * c + (width B n + (Fintype.card (Charge s n) : ℝ)) + 1 ≤
      ((2*B*tiles n : ℕ) : ℝ) := by
  rw [cast_width]
  push_cast
  linarith only [card_le s n, mul_le_mul_of_nonneg_left hc (show 0 ≤ (tiles n : ℝ)
    from Nat.cast_nonneg _), hn]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
