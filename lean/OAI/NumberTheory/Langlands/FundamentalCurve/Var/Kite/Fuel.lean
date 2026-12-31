module

public import OAI.NumberTheory.Langlands.DegreeFuel
public import OAI.NumberTheory.Langlands.FuelShift
public import OAI.NumberTheory.Langlands.FuelPerturb
public import OAI.NumberTheory.Langlands.CutTilt

/-!
# Linking raw fuel, centered fuel and degree energy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L]

/-- Finite raw second moment. -/
structure FiniteFuel (p : L → Prop) (d : L → ℝ) : Prop where
  isRaw : IsRaw p d
  ne : fuel p d ≠ ∞

variable {p : L → Prop} {d e : L → ℝ}

section
variable [CutOK L]

lemma FiniteFuel.add (h : FiniteFuel p d) (g : FiniteFuel p e) :
    FiniteFuel p (fun x => d x + e x) :=
  ⟨h.isRaw.add g.isRaw, (h.isRaw.fuel_add_lt_top g.isRaw
    (lt_top_iff_ne_top.mpr h.ne) (lt_top_iff_ne_top.mpr g.ne)).ne⟩

lemma FiniteFuel.mul (h : FiniteFuel p d) {s : ℝ} (hs : 0 ≤ s) :
    FiniteFuel p (fun x => s * d x) :=
  ⟨h.isRaw.mul hs, by rw [h.isRaw.fuel_mul hs]; exact ENNReal.mul_ne_top (by finiteness) h.ne⟩

/-- Centered fuel. -/
def about (p : L → Prop) (d : L → ℝ) (s : ℝ) := fuel p (fun x => d x - s * rk x)

lemma about_eq (h : IsRaw p d) (s : ℝ) :
    (about p d s : EReal) = ↑(fuel p d) + ↑(s^2 * rk (⊤ : L) - 2*s*d ⊤ : ℝ) := by
  simpa [about, sub_eq_add_neg, add_comm] using h.fuel_shift (-s)

lemma about_ne_top (h : IsRaw p d) (s : ℝ) : about p d s ≠ ∞ ↔ fuel p d ≠ ∞ := by
  have q (x : ℝ≥0∞) : (x : EReal) ≠ ⊤ ↔ x ≠ ∞ := by simp
  rw [← q, about_eq h, EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _), q]

lemma about_real (h : IsRaw p d) (hne : fuel p d ≠ ∞) (s : ℝ) :
    (about p d s).toReal =
      (fuel p d).toReal - 2*s*d ⊤ + rk (⊤ : L)*s^2 := by
  have := congrArg EReal.toReal (about_eq h s)
  rw [EReal.toReal_add (by simpa) (by simp) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at this
  simp only [EReal.toReal_coe_ennreal, EReal.toReal_coe] at this
  rw [this]
  ring

lemma about_mean (h : IsRaw p d) (hne : fuel p d ≠ ∞)
    {s m : ℝ} (hm : rk (⊤ : L) = m) (he : d ⊤ = m*s) :
    (about p d s).toReal = (fuel p d).toReal - m*s^2 := by
  rw [about_real h hne, he, hm]
  ring


end

/-- The raw data are a restriction of a degree with both endpoints included. -/
structure On (p : L → Prop) (d : L → ℝ) (D : Degree L) : Prop where
  bot : p ⊥
  top : p ⊤
  value {x} : p x → D x = d x

structure Fits (p : L → Prop) (d : L → ℝ) (D : Degree L) : Prop extends On p d D where
  exact {x} : D x ≠ ⊥ → p x

variable {D : Degree L}

lemma On.finite (h : On p d D) {x} (hx : p x) : D x ≠ ⊥ := by simp [h.value hx]

lemma On.total (h : On p d D) : D.total = d ⊤ := by
  rw [← EReal.coe_eq_coe_iff, D.coe_total, h.value h.top]

lemma On.isRaw (h : On p d D) : IsRaw p d := by
  refine ⟨h.bot, h.top,?_,?_⟩
  · simpa using (h.value h.bot).symm
  · obtain ⟨C, hC⟩ := D.bounded
    refine ⟨C, fun x hx => ?_⟩
    simpa [h.value hx] using hC x

lemma fitsRaw (D : Degree L) : Fits D.rawP D.rawD D where
  bot := D.isRaw.bot
  top := D.isRaw.top
  value hx := (D.coe_rawD hx).symm
  exact := id


lemma Fits.rawP (h : Fits p d D) : D.rawP = p :=
  funext fun _ => propext ⟨h.exact, h.finite⟩

lemma On.rawD (h : On p d D) {x} (hx : p x) : D.rawD x = d x := by
  simp [Degree.rawD, h.value hx]

variable [CutOK L]
lemma On.slice {a b : L} (h : On p d D) (hab : a ≤ b) (ha : p a) (hb : p b) :
    On (fun x : RankIcc hab => p x.val) (fun x => d x.val - d a)
      (D.slice hab (h.finite ha) (h.finite hb)) where
  bot := ha
  top := hb
  value hx := by rw [D.slice_apply, h.value hx, h.value ha, EReal.coe_sub]

lemma Fits.slice {a b : L} (h : Fits p d D) (hab : a ≤ b) (ha : p a) (hb : p b) :
    Fits (fun x : RankIcc hab => p x.val) (fun x => d x.val - d a)
      (D.slice hab (h.finite ha) (h.finite hb)) where
  toOn := h.toOn.slice hab ha hb
  exact hx := h.exact ((D.slice_ne_bot_iff ..).mp hx)

/-- Tilt at one cut. -/
def tilt (D : Degree L) (B : ℝ) (C : L) := D + B.toNNReal • Degree.cut C

lemma tilt_apply {B : ℝ} (hB : 0 ≤ B) (C x) :
    tilt D B C x = D x + ↑(B * rk (x ⊓ C) : ℝ) := by
  simp [tilt, hB]

lemma Fits.tilt {B : ℝ} (h : Fits p d D) (hB : 0 ≤ B) (C) :
    Fits p (fun x => d x + B * rk (x ⊓ C)) (tilt D B C) where
  bot := h.bot
  top := h.top
  value hx := by rw [tilt_apply hB, h.value hx, EReal.coe_add]
  exact hx := h.exact (by intro e; rw [tilt_apply hB, e, EReal.bot_add] at hx; exact hx rfl)


lemma Fits.energy (h : Fits p d D) : D.energy = fuel p d := by
  rw [D.energy_eq_fuel, h.rawP]
  exact fuel_congr h.top (fun _ => h.rawD)

lemma Fits.profit (h : Fits p d D) : D.profit = rawProfit p d := by
  funext t
  rw [← D.rawProfit_eq, h.rawP, rawProfit_congr (fun _ => h.rawD)]

lemma On.fuel_le (h : On p d D) : fuel p d ≤ D.energy := by
  rw [D.energy_eq_fuel]
  refine Langlands.fuel_le (fun t => h.isRaw.profit_le (fun x hx => ?_)) (h.rawD h.top).le
  rw [← h.rawD hx]
  exact D.isRaw.net_le (h.finite hx) t

lemma On.finiteFuel (h : On p d D) (hf : D.energy ≠ ∞) : FiniteFuel p d :=
  ⟨h.isRaw, ne_top_of_le_ne_top hf h.fuel_le⟩

lemma FiniteFuel.tilt {B : ℝ} (h : FiniteFuel p d) (hB : 0 ≤ B) (C : L) :
    FiniteFuel p (fun x => d x + B * rk (x ⊓ C)) := by
  apply h.add
  apply FiniteFuel.mul _ hB
  have hr : IsRaw p (fun x => rk (x ⊓ C)) :=
    ⟨h.isRaw.bot, h.isRaw.top, by simp, rk C, fun _ _ => rk_mono inf_le_right⟩
  refine ⟨hr, (hr.fuel_lt_top_of_bounds (C := 1) ?_ ?_).ne⟩
  · intro x _
    rw [one_mul]
    exact rk_mono inf_le_left
  · intro x _
    rw [top_inf_eq, one_mul]
    exact (sub_nonpos.mpr (rk_mono inf_le_right)).trans (sub_nonneg.mpr (rk_mono le_top))

lemma energy_of_support (c : ℝ) (hp : D.profit c = 0)
    (hn : D.profit (-c) = D.total + c * rk (⊤ : L)) : D.energy ≠ ∞ := by
  rw [D.energy_eq_fuel]
  refine (D.isRaw.fuel_lt_top_of_bounds (C := c) (fun x hx => ?_) (fun x hx => ?_)).ne
  · have := D.isRaw.net_le hx c
    rwa [D.rawProfit_eq, hp, sub_nonpos] at this
  · have := D.isRaw.net_le hx (-c)
    rw [D.rawProfit_eq, hn] at this
    rw [D.rawD_top]
    linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
