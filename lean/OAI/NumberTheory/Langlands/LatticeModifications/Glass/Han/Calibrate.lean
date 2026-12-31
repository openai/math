module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han.Reckon
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Calibrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Annual.Files

/-!
# Annual royalty calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han


set_option autoImplicit false

open Filter Crystal Lucent
open scoped Topology

variable {ι F : Type} [Fintype ι] {K : Set (ι → ℝ)}

private lemma ones (good : GoodCone K) (stable : ∀ x ∈ K, x + 1 ∈ K) (ne : K.Nonempty)
    {b c : ℝ} (h : ∀ z ∈ K, (∀ i, 1 ≤ z i) → b ≤ c * ∏ i, z i) :
    b ≤ c := by
  obtain ⟨x, hx⟩ := ne
  have lim : Tendsto (fun t : ℝ => c * ∏ i, (t * x i + 1)) (𝓝[>] 0) (𝓝 c) := by
    simpa [ContinuousWithinAt] using (show ContinuousAt (fun t : ℝ => c * ∏ i, (t * x i + 1)) 0 by fun_prop)
      |>.continuousWithinAt (s := Set.Ioi 0)
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h _ (stable _ (good.smul_mem ht hx))
    (fun i => le_add_of_nonneg_left (mul_pos ht (good.pos hx i)).le)

variable [Preorder F] [Zero F] {f : F → ℝ}

private lemma strict {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Lowers α]
    {D : Chart ι F α} {b} (clear : ClearChart K f D b)
    {z} (hz : z ∈ wing K) {s} (hs : 0 ≤ s) {h : ℝ} (hp : 1 ≤ h) :
    gap (D s z h) (D 0 z 1) =
      f s * (b * (simplexCall z h - simplexCall z 1)) := by
  rw [mul_sub, mul_sub, ← clear.clear z hz h, ← clear.clear z hz 1,
    ← clear.scale hz s h, ← clear.scale hz s 1]
  unfold gap
  rw [inf_comm, clear.inter hz hs hp, inf_bot_eq, inf_bot_eq]
  ring

universe u
variable {I : Type u} {J : Type} {U : UFrame I} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {X : ℕ → Aerial C} {D : ∀ n, Chart ι F ((X n).Pic v)} {claim : ℝ}

omit [Preorder F] in
private lemma reads {R : Run J} {E}
    (bind : (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) E)
    {z} (hz : z ∈ wing K) (s) (h : ℝ) :
    Tendsto (fun j =>
      gap (D (R.choice j) s (R.depth j • z) (R.width j * h))
        (D (R.choice j) 0 (R.depth j • z) (R.width j * 1)) /
          (R.width j * R.unit (Fintype.card ι) j))
      R.year.f (𝓝 (gap (E s z h) (E 0 z 1))) := by
  have : ∀ j, Unique (R.depot.racks j) := fun _ => (inferInstance : Unique Unit)
  simpa only [Fintype.sum_unique] using! (bind _ hz s h).gap (bind _ hz 0 1)

theorem calibrated
    (good : GoodCone K) (stable : ∀ x ∈ K, x + 1 ∈ K)
    (s : ℝ → F) (path : ∀ t > 0, 0 ≤ s t ∧ f (s t) = Real.exp (-t))
    (stage : ∀ k z, z ∈ K → ∀ m > 0, (∀ i, m ≤ z i) →
      ∀ g h H, g ≤ H → 0 < h → h < H → ∀ n δ, 0 < δ →
      royalty n (Fintype.card ι) δ
        (fun t => gap (D k (s t) z h) (D k 0 z g)) ≤
      claim * (H / m) ^ Fintype.card ι * (H - g)) :
    Calibrated v K f X D claim := by
  intro ne J R E b clear bind
  refine ones good stable ne ?_
  intro z hz low
  have wz := good.toWing hz
  refine calibrate_factor (good.pos hz) clear.nonneg ?_
  intro h hp H hH δ hd n
  let raw (j) (t) :=
    gap (D (R.choice j) (s t) (R.depth j • z) (R.width j * h))
      (D (R.choice j) 0 (R.depth j • z) (R.width j * 1))
  let d := Fintype.card ι
  refine le_of_tendsto
    (royalty_tendsto (l := R.year.f)
      (G := fun j t => raw j t / (R.width j * R.unit d j)) n d hd ?_) ?_
  · intro t ht
    rw [← (path t ht).2, ← strict clear wz (path t ht).1 hp.le]
    exact reads bind wz _ _
  refine .of_forall (fun j => ?_)
  have dep := R.depth_pos j
  have wid := R.width_pos j
  rw [royalty_div, Run.unit, div_le_iff₀ (by positivity)]
  refine (stage (R.choice j) _ (good.smul_mem dep hz)
    _ dep (fun i => (le_mul_of_one_le_right dep.le (low i)))
    (R.width j * 1) (R.width j * h) (R.width j * H)
    (mul_le_mul_of_nonneg_left (hp.trans hH).le wid.le)
    (mul_pos wid (zero_lt_one.trans hp)) (by gcongr) n δ hd).trans_eq ?_
  rw [← div_mul_eq_mul_div, mul_pow]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han
