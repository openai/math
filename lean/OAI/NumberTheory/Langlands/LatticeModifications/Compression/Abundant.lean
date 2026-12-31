module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Scaled
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BoxBasic

/-!
# Choosing grids

We use factorials to bundle finitary choices of common scalar divisibility.
A box with bins and depth sufficiently divisible can meet arbitrary finite
compatibility requests, including from other grids related via a common lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Filter

def abundant : Filter ℕ+ :=
  map (fun n : ℕ => ⟨n.factorial, n.factorial_pos⟩) atTop

set_option backward.isDefEq.respectTransparency.types false in
instance : NeBot abundant := by unfold abundant; infer_instance

lemma ev_dvd (m : ℕ) (hm : 0 < m) : ∀ᶠ n in abundant, m ∣ n.val := by
  erw [abundant,eventually_map]
  exact (eventually_ge_atTop m).mono fun _ hn => Nat.dvd_factorial hm hn

lemma ev_large (r : ℝ) : ∀ᶠ n in abundant, r ≤ n.val := by
  obtain ⟨m,hm⟩ := exists_nat_gt r
  filter_upwards [ev_dvd (m+1) (by omega)] with n hn
  exact hm.le.trans (Nat.cast_le.mpr (Nat.le_of_lt (Nat.le_of_dvd n.pos hn)))

lemma ev_big {ε : ℝ} (h : 0 < ε) : ∀ᶠ n in abundant, 1 ≤ ε * n.val := by
  filter_upwards [ev_large (1/ε)] with n hn
  exact (div_le_iff₀' h).mp hn

variable {ι : Type}

/-- Homogeneous box from depth d and bins n. -/
def homBox (ι : Type) (d n : ℕ+) : Box ι := fun _ => ⟨n,d⟩

def grain (σ : V ι) (d : ℕ+) : V ι := fun i => σ i / d.val

def spanBox (σ : V ι) (n : ℕ+) : V ι := fun i => n.val * σ i

lemma homBox_mesh (σ : V ι) (d n : ℕ+) :
    (homBox ι d n).mesh σ = grain σ d := rfl

lemma homBox_side (σ : V ι) (d n : ℕ+) :
    (homBox ι d n).side σ = spanBox σ n := rfl

variable {σ : V ι} {ε δ : ℝ}
variable {M : Lab finiteKit}

lemma Box.Good.mono {b : Box ι} (h : b.Good ε) (he : ε ≤ δ) :
    b.Good δ := fun i =>
  ⟨(h i).1.trans (mul_le_mul_of_nonneg_right he (by positivity)),
    (h i).2.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

lemma ev_good (ι : Type) (h : 0 < ε) :
    ∀ᶠ d in abundant, ∀ᶠ n in abundant, (homBox ι d n).Good ε := by
  filter_upwards [ev_big h] with d hd
  filter_upwards [ev_big h] with n hn
  exact fun _ => ⟨hn,hd⟩

lemma ev_supports (u : Option (Smooth ι M)) :
    ∀ᶠ d in abundant, ∀ n, (homBox ι d n).Supports u := by
  cases u with
  | none => simp [Box.Supports]
  | some s =>
    filter_upwards [ev_dvd (s.scale.d.val * s.scale.q.val) (by positivity)] with d hd
    rintro n s he
    cases he
    exact hd

lemma grain_pos (h : Vpos σ) (d) : Vpos (grain σ d) :=
  (homBox ι d d).mesh_pos h

lemma net_le_grain (σ : V ι) (d) : net σ ≤ net (grain σ d) :=
  net_le ((homBox ι d d).blur_mem σ)

lemma grain_le (h : Vpos σ) {d : ℕ+} (hd : 1 ≤ ε * d.val) (i : ι) :
    grain σ d i ≤ ε * σ i := by
  apply (div_le_iff₀ (show (0:ℝ) < d.val by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hd (h i).le]

lemma tick_div_mem (s : ℝ) {d n : ℕ+} (hd : d.val ∣ n.val) :
    s / d.val ∈ ticks (s / n.val) := by
  obtain ⟨k,hk⟩ := hd
  have : s / d.val = k * (s / n.val) := by
    field_simp
    rw [hk]
    push_cast
    ring
  rw [this]
  exact nat_mul_tick ..

lemma nsmul_mem_grain {x} {m : ℕ} (hm : 0 < m) {d n : ℕ+}
    (hn : d.val * m ∣ n.val)
    (hx : m • x ∈ net (grain σ d)) : x ∈ net (grain σ n) := by
  intro i
  have hh := tick_div (hx i) m
  rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)] at hh
  apply ticks_le _ hh
  change σ i / d.val / m ∈ ticks _
  rw [show σ i / d.val / m = σ i / (↑(d.val * m) : ℝ) by push_cast; field_simp]

  exact tick_div_mem (d := ⟨_,mul_pos d.pos hm⟩) _ hn

lemma spanBox_eq (σ : V ι) (n : ℕ+) : spanBox σ n = n.val • σ :=
  funext fun _ => (nsmul_eq_mul ..).symm

lemma spanBox_le (σ : V ι) (n : ℕ+) : net (spanBox σ n) ≤ net σ :=
  net_le fun _ => nat_mul_tick ..

lemma exists_nsmul_of_spanBox {m : ℕ} {n : ℕ+} (h : m ∣ n.val)
    {x} (hx : x ∈ net (spanBox σ n)) :
    ∃ y ∈ net σ, m • y = x := by
  rw [spanBox_eq] at hx
  obtain ⟨z,hz,rfl⟩ := net_nsmul_image σ n.val hx
  obtain ⟨k,hk⟩ := h
  exact ⟨_,(net σ).nsmul_mem hz k,by rw [hk,mul_smul]⟩

variable [Fintype ι]

lemma ev_grain (σ : V ι) (b : Box ι) :
    ∀ᶠ d in abundant, b.mesh σ ∈ net (grain σ d) := by
  apply eventually_all.mpr
  exact fun i => (ev_dvd _ (b i).depth.pos).mono fun _ hd => tick_div_mem _ hd

omit [Fintype ι] in
lemma ev_spanBox {S T : AddSubgroup (V ι)} (hp : 0 < S.relIndex T)
    (ht : net σ ≤ T) :
    ∀ᶠ n in abundant, net (spanBox σ n) ≤ S := by
  filter_upwards [ev_dvd _ hp] with n hn
  intro x hx
  obtain ⟨y,hy,rfl⟩ := exists_nsmul_of_spanBox hn hx
  exact (S.addSubgroupOf T).nsmul_index_mem ⟨y,ht hy⟩

/-- The finer torus c can be tiled by boxes b in changed coordinates. -/
structure Tiling (σ : V ι) (L : V ι ≃ₗ[ℝ] V ι) (b c : Box ι) : Prop where
  pos : Vpos σ
  mesh : warp L (b.mesh σ) ≤ net (c.mesh σ)
  period : net (c.side σ) ≤ warp L (b.side σ)

variable {b : Box ι} {L : V ι ≃ₗ[ℝ] V ι}

lemma ev_tiling_side (h : Vpos σ) {d : ℕ+}
    (hm : warp L (b.mesh σ) ≤ net (grain σ d)) :
    ∀ᶠ n in abundant, Tiling σ L b (homBox ι d n) := by
  have hp := (hasVol_warp L (b.side_pos h)).relIndex_pos (hasVol_net (grain_pos h d))
    ((warp_mono (net_le (b.side_mem_mesh σ))).trans hm)
  exact (ev_spanBox hp (net_le_grain σ d)).mono fun _ he => ⟨h,hm,he⟩

lemma ev_tiling (h : Vpos σ) (b : Box ι) :
    ∀ᶠ d in abundant, ∀ᶠ n in abundant, Tiling σ (.refl _ _) b (homBox ι d n) :=
  (ev_grain σ b).mono fun _ hd => ev_tiling_side h (net_le hd)

variable {B B' : Type} [AddCommGroup B] [Finite B] [AddCommGroup B']

lemma ev_tiling_change {J : ML ι B} [IsML J] (h : Vpos σ)
    (hb : J ≤ grid (b.mesh σ) B) {d : ℕ+} {e : B ≃+ B'}
    (hd : J.push L e ≤ grid (grain σ d) B') :
    ∀ᶠ d in abundant, ∀ᶠ n in abundant, Tiling σ L b (homBox ι d n) := by
  have hp := relIndex_grid_pos (b.mesh_pos h) hb
  filter_upwards [ev_dvd _ (mul_pos d.pos hp)] with n hn
  apply ev_tiling_side h
  intro x hx
  obtain ⟨y,rfl⟩ := L.surjective x
  let z : G ι B := (y,0)
  let K := grid (b.mesh σ) B
  have hz : z ∈ K := mem_grid_iff.mpr (apply_mem_warp.mp hx)
  apply nsmul_mem_grain hp hn
  rw [← map_nsmul]
  have hz' : J.relIndex K • z ∈ J := (J.addSubgroupOf K).nsmul_index_mem ⟨z,hz⟩
  exact mem_grid_iff.mp (hd ((ML.move_mem_push J L e _).mpr hz'))

lemma ev_tiling_pair {J : ML ι B} [IsML J] (h : Vpos σ)
    (hb : J ≤ grid (b.mesh σ) B) {c : Box ι} {e : B ≃+ B'}
    (hc : J.push L e ≤ grid (c.mesh σ) B') :
    ∀ᶠ d in abundant, ∀ᶠ n in abundant, Tiling σ L b (homBox ι d n) :=
  let ⟨_,hd⟩ := (ev_grain σ c).exists
  ev_tiling_change h hb (hc.trans (grid_le hd))

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
