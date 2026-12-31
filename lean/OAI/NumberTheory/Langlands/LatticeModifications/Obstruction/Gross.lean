module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Ticket
public import OAI.NumberTheory.Langlands.Score.NormalizedLaw
public import OAI.NumberTheory.Langlands.PairInd

/-!
# Gross and net earnings from a score
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {L : Type*} [CompleteLattice L] [Ranked L]

def gross (d : L → ℝ) (X : Score L) :=
  collect d X / rk (⊤ : L)

def earn (d : L → ℝ) (F X : Score L) :=
  gross d X - X.nd2 F ^ 2 / 2

def bonus (F : Score L) (x : L) := F.pair (.ind x)
def tilt (d : L → ℝ) (F : Score L) (x : L) := d x + bonus F x
def center (d : L → ℝ) (a : ℝ) (x : L) := d x + -a * rk x

def plan (d : L → ℝ) (F : Score L) := slope (tilt d F)
def best (d : L → ℝ) (F : Score L) := earn d F (plan d F)

variable {d g : L → ℝ} {X F : Score L} {c k : ℝ}
variable [CutOK L]

lemma gross_bonus (hF : F.L2) (hX : X.L2) :
    gross (bonus F) X = F.npair X := by
  rw [gross,collect,bonus,Score.pair_ind_top,Score.npair]
  exact congrArg (· / rk (⊤ : L)) (ticket_pair hF hX).2.symm

lemma gross_flat (a : ℝ) (hX : X.L1) :
    gross (fun x => a * rk x) X = a * X.nmean := by
  rw [gross,collect,Score.nmean, ← mul_div_assoc]
  exact congrArg (· / rk (⊤ : L)) ((ticket_mean hX).mul a).2.symm


lemma cut_of_zero (h : rk (⊤ : L) = 0) (x : L) : x = ⊥ := by
  by_contra ne
  have lt : rk (⊥ : L) < rk x := rk_strictMono (bot_lt_iff_ne_bot.mpr ne)
  exact (lt.trans_le (rk_mono le_top)).ne (rk_bot.trans h.symm)

lemma eq_of_zero (h : rk (⊤ : L) = 0) (X Y : Score L) : X = Y := by
  ext t
  exact (cut_of_zero h _).trans (cut_of_zero h _).symm

lemma mass_nd2 (X F : Score L) :
    rk (⊤ : L) * X.nd2 F ^ 2 = X.d2 F ^ 2 := by
  rw [Score.nd2_sq_eq]
  by_cases h : rk (⊤ : L) = 0
  · simp [h,eq_of_zero h X F]
  exact mul_div_cancel₀ _ h

omit [CutOK L] in
lemma earn_of_zero (h : rk (⊤ : L) = 0) : earn d F X = 0 := by
  simp [earn,gross,Score.nd2,h]

namespace Regular

lemma gross_add (h : Regular d c) (k' : Regular g k) (hX : X.L1) :
    gross (fun x => d x + g x) X = gross d X + gross g X := by
  rw [gross,gross,gross, ← add_div]
  exact congrArg (· / rk (⊤ : L)) ((h.ticket hX).add (k'.ticket hX)).2.symm

lemma center (h : Regular d c) (a : ℝ) :
    Regular (center d a) (c + |a|) := by
  rw [← abs_neg a]
  exact h.add (.flat _)

lemma gross_center (h : Regular d c) (a : ℝ) (hX : X.L1) :
    gross (Obstruction.center d a) X = gross d X - a * X.nmean := by
  unfold Obstruction.center
  rw [h.gross_add (.flat _) hX,gross_flat _ hX,neg_mul,sub_eq_add_neg]


lemma mass_gross (h : Regular d c) (X : Score L) :
    rk (⊤ : L) * gross d X = collect d X := by
  rw [gross]
  by_cases hr : rk (⊤ : L) = 0
  · have e (x) : d x = 0 := (cut_of_zero hr x).symm ▸ h.bot
    simp [hr,collect,e]
  exact mul_div_cancel₀ _ hr

lemma mass_earn (h : Regular d c) (F X : Score L) :
    rk (⊤ : L) * earn d F X = collect d X - X.d2 F ^ 2 / 2 := by
  rw [earn,mul_sub,h.mass_gross, ← mul_div_assoc,mass_nd2]

end Regular

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
