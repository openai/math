module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large

/-!
# Pulse projection: parameters at a large scale

Allocate a new activation radius each month (application of one pulse).
Numerical estimates for geometry at either panel. Build the high-panel
sampler grid with equal numbers of groups and choices per group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open ArithmeticIntersections

open Filter

/-- We take δ⁸ = d, so δ⁴ = √d is the error used for the edges.
All three are negligible. -/
def δ (s : Scale) := Real.sqrt (Real.sqrt (Real.sqrt s.d))

lemma δ_pos (s : Scale) : 0 < δ s :=
  Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos s.d_pos))

lemma δ_four (s : Scale) : δ s ^ 4 = Real.sqrt s.d := by
  unfold δ
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt, Real.sq_sqrt] <;> positivity

lemma δ_eight (s : Scale) : δ s ^ 8 = s.d := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, δ_four, Real.sq_sqrt s.d_pos.le]

/-- Increase in radius for safe input flags at r, mesh budget G. -/
def raise (G r : ℝ) := 100 * (G + r)

/-- Parameters at a high panel. G mesh budget, r allowance per input,
R old radius (zero for seeding), M new radius. -/
structure Dial (s : Scale) (g : Geo) (H : Box) (G r R M : ℝ) : Prop where
  large : s.Large
  high : s.High H
  budget : g.C.Budget s G
  mesh : 1 ≤ G
  pos : 0 < r
  base : 0 ≤ R
  new : M = R + raise G r
  margin : 10 * M * δ s ≤ 1

variable {s : Scale} {g : Geo} {H L : Box} {G r R M : ℝ}

namespace Dial

variable (h : Dial s g H G r R M)

include h

lemma g0 : 0 ≤ G := le_trans zero_le_one h.mesh

lemma big : 1 ≤ M := by rw [h.new, raise]; linarith [h.mesh, h.pos, h.base]

lemma mpos : 0 < M := lt_of_lt_of_le zero_lt_one h.big

lemma large_r : r ≤ M := by rw [h.new, raise]; linarith [h.mesh, h.pos, h.base]

lemma large_R : R ≤ M := by rw [h.new, raise]; linarith [h.mesh, h.pos]

lemma large_G : G ≤ M := by rw [h.new, raise]; linarith [h.mesh, h.pos, h.base]

lemma gap : δ s * M ≤ 1 := by linarith [h.margin]

lemma δ_tenth : δ s ≤ 1/10 := by
  nlinarith [h.margin, mul_le_mul_of_nonneg_right h.big (δ_pos s).le]

lemma δ_lt : δ s < 1 := lt_of_le_of_lt h.δ_tenth (by norm_num)

lemma err_le : δ s ^ 4 ≤ δ s :=
  pow_le_of_le_one (δ_pos s).le h.δ_lt.le (by decide)

lemma d_err : s.d ≤ δ s ^ 4 := by
  rw [← δ_eight]
  exact pow_le_pow_of_le_one (δ_pos s).le h.δ_lt.le (by decide)

lemma slack : 1000 * M^3 * s.d ≤ δ s ^ 4 := by
  have := h.mpos
  have := δ_pos s
  calc
    _ = (10 * M * δ s)^3 * δ s ^ 5 := by rw [← δ_eight]; ring
    _ ≤ 1^3 * δ s ^ 5 := by gcongr; exact h.margin
    _ ≤ _ := by
      rw [one_pow, one_mul]
      exact pow_le_pow_of_le_one (δ_pos s).le h.δ_lt.le (by decide)

lemma small_of {x : ℝ} (hx : x ≤ 1000 * M^3) : x * s.d ≤ δ s ^ 4 :=
  le_trans (mul_le_mul_of_nonneg_right hx s.d_pos.le) h.slack

lemma c_small : s.c ≤ s.d :=
  pow_le_of_le_one s.d_pos.le h.large.d_le (by decide)

lemma mass : H.mass ≤ 1 := by
  rw [Box.mass, h.high.age]
  linarith [h.high.mini.2, h.large.d_small]

lemma moment : 1 ≤ H.moment := by
  rw [Box.moment, h.high.age, one_mul]
  apply le_trans _ (lower_len _)
  apply le_trans _ (mul_le_mul_of_nonneg_left h.high.mini.1 H.band.lower_pos.le)
  rw [FBand.lower, Scale.d, ← Real.exp_add, Real.one_le_exp_iff]
  have hx := h.large.pow_mono (show 1 ≤ 74 from by decide)
  rw [pow_one] at hx
  linarith [h.high.left, h.large.pos]

lemma mass_low (hl : s.Low L) : 1 ≤ L.mass * s.d := by
  rw [Box.mass]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl.mini.1 L.pos.le)
    s.d_pos.le)
  apply le_of_mul_le_mul_left _ L.band.lower_pos
  rw [mul_one, ← mul_assoc, ← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl.lower s.d_pos.le) s.d_pos.le)
  rw [FBand.lower, s.c_exp, Scale.d, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hx := h.large.pow_mono (show 1 ≤ 64 from by decide)
  rw [pow_one] at hx
  linarith [L.band.lt, hl.right, h.large.pos]

omit h in
lemma moment_low (hl : s.Low L) : L.moment ≤ 2*s.c^2 := calc
  _ ≤ L.age * (L.band.upper * L.band.len) :=
    mul_le_mul_of_nonneg_left (upper_len _) L.pos.le
  _ ≤ L.age * (L.band.upper * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (L.band.len_le.trans (by norm_num [bandwidth])) L.band.upper_pos.le) L.pos.le
  _ ≤ _ := by rw [mul_one, mul_comm]; exact hl.upper

omit h in
lemma apart (K : Sky) (hl : s.Low L) (hh : s.High H) :
    (box K .high H).Apart (box K .low L) := by
  filter_upwards with z
  by_contra! hm
  rw [mem_box, mem_box] at hm
  have m0 : 0 ≤ s.M := by unfold Scale.M; positivity
  linarith [hm.1.1, hm.2.2, hl.right, hh.left, pow_nonneg m0 64, pow_nonneg m0 74]

lemma energy : G * H.mass * H.age * H.band.lower ≤ G * H.moment := by
  rw [Box.mass, Box.moment, h.high.age, one_mul, one_mul, mul_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.g0
  rw [mul_comm]
  exact lower_len _

lemma energy_low (hl : s.Low L) :
    G * L.mass * L.age * L.band.lower ≤ G * L.mass * (2*s.c^2) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.g0 L.mass_pos.le)
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right L.band.lower_lt_upper.le L.pos.le) hl.upper

/-- Reserve for two extra trim endpoints. -/
lemma mesh_limit : Real.exp (s.M ^ 110) + 2 ≤ Real.exp (s.M ^ 250) := calc
  _ ≤ Real.exp (s.M ^ 110) * Real.exp 2 := by
    have he : 1 ≤ Real.exp (s.M ^ 110) := Real.one_le_exp (pow_nonneg h.large.pos.le _)
    nlinarith [Real.add_one_le_exp 2]
  _ ≤ _ := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [h.large.grows 110 250, h.large.big 110]

private lemma ceil_bound {n : ℕ} (hn : (n : ℝ) * s.c ≤ 2 * H.moment) :
    (n : ℝ) * n + 1 ≤ Real.exp (s.M^110) := by
  have ho : (n : ℝ) ≤ Real.exp (s.M^80) := by
    apply le_of_mul_le_mul_right (hn.trans _) s.c_pos
    calc
      _ ≤ Real.exp 1 * H.band.upper := by
        apply mul_le_mul _ _ H.moment_pos.le (Real.exp_pos _).le
        · linarith [Real.add_one_le_exp 1]
        · rw [Box.moment, h.high.age, one_mul, FBand.moment]
          linarith [H.band.lower_pos]
      _ ≤ _ := by
        rw [FBand.upper, ← Real.exp_add, s.c_exp, ← Real.exp_add, Real.exp_le_exp]
        have hx := h.large.pow_mono (show 1 ≤ 78 from by decide)
        rw [pow_one] at hx
        linarith [h.high.right, h.large.grows 78 80, h.large.big 78]
  calc
    _ ≤ Real.exp (s.M^80) * Real.exp (s.M^80) + 1 := by gcongr
    _ ≤ Real.exp (s.M^80 + s.M^80) * Real.exp 1 := by
      rw [← Real.exp_add]
      have : 1 ≤ Real.exp (s.M^80 + s.M^80) := Real.one_le_exp (by have := h.large.pos; positivity)
      nlinarith [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [h.large.grows 80 110, h.large.big 80]

/-- Use n groups each of n cells where n is about high panel moment divided
by c; a selected slot thus has moment about c. -/
lemma canvas : ∃ c : Canvas g H, c.Fit s (δ s) := by
  let n := ⌈H.moment / s.c⌉₊
  have hpos : 0 < H.moment / s.c := div_pos H.moment_pos s.c_pos
  have hn : 0 < n := Nat.ceil_pos.mpr hpos
  obtain ⟨c, he, he', hc⟩ := Canvas.exists_canvas g H n n hn hn
  have hlo : H.moment ≤ (n : ℝ) * s.c := (div_le_iff₀ s.c_pos).mp (Nat.le_ceil _)
  have hhi : (n : ℝ) * s.c ≤ 2 * H.moment := calc
    _ ≤ (H.moment / s.c + 1) * s.c :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le s.c_pos.le
    _ ≤ _ := by
      rw [add_mul, div_mul_cancel₀ _ s.c_pos.ne']
      linarith [h.c_small, h.moment, h.large.d_le]
  have hlimit : (c.cut.card : ℝ) ≤ Real.exp (s.M ^ 110) :=
    le_trans (by exact_mod_cast hc) (h.ceil_bound hhi)
  refine ⟨c, h.high, hlimit, fun i => ?_, ?_, ?_, δ_pos _, h.δ_lt, ?_⟩
  · exact (h.budget.one h.high.mini.1 (hlimit.trans (by linarith [h.mesh_limit]))
      ((c.grid.block i).piece g.C)).1
  · apply (le_div_iff₀ c.k_pos').mpr
    rw [he']
    linarith
  · apply (div_le_iff₀ c.k_pos').mpr
    rw [he', mul_comm]
    exact hlo
  · apply le_trans _ (h.c_small.trans h.d_err)
    rw [div_le_iff₀ c.n_pos', he, mul_comm]
    exact h.moment.trans hlo

end Dial

lemma exists_high (hs : s.Large) : ∃ H, s.High H := by
  let b : Arc := ⟨s.M^74, s.M^74+s.d, by linarith [s.d_pos],
    by rw [bandwidth]; linarith [hs.d_small]⟩
  refine ⟨⟨b, 1, zero_lt_one⟩, le_rfl, ?_, rfl, ?_⟩
  · change s.M^74+s.d ≤ _
    linarith [hs.grows 74 78, hs.big 74, hs.d_small]
  · have : b.len = s.d := by simp [FBand.len, b]
    exact ⟨this.ge, this.le.trans (by linarith [s.d_pos])⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
