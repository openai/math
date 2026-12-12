module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedDigits


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates

open Equiv Real DigitWindows OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet unitInterval

section

variable [OperatorBounds] {ι : Type} (C : PriceSystem ι) (P : Sites C.mood) [Digit]

section

variable {X A B : Type} [Alphabet X] [Alphabet A] [Alphabet B]
  (e : X ≃ A × B) (a : Hall C (P.row A)) (b : Hall C (P.row B))

/-- Literal chart state. -/
def factor :=
  run (P.embed e.symm) (run (P.zip A B) (a ⊠ b))

def gridStep (l t : ℝ) : Hall C (P.row X) :=
  factor C P e (C.ghz (P.row A) 0 l) (C.ghz (P.row B) 0 t)

end

variable (K : Region) {ιw X Y : Type} [Fintype ιw] [Alphabet X] [Alphabet Y]
    (e : Y ≃ Columns ιw K) (c : ℤ) (h : ℕ) (l t : ℝ)

/-- Step. -/
def full : Hall C (P.row Y) := gridStep C P (cutExt K e c) l t

variable (ιw) in
def centerStep : Hall C (P.row (Columns ιw (rest K h))) :=
  gridStep C P ((rest K h).chop ιw c) l t

/-- Step on retained digits (discarded digits at Q). -/
def strip : Hall C (P.row Y) :=
  factor C P (cutExt K e (atDigit K h)) (hallO _ _)
    (centerStep C P K ιw c h l t)

variable (X) in
/-- With main input cold and sites zipped. -/
def raised : Hall C (P.row (X × Y)) :=
  run (P.zip X Y) (hallO _ _ ⊠ strip C P K e c h l t)

/-- Exact retained identity predicate, for a pair whose squared distance
splits. -/
structure Split {W : Type*} [MetricSpace W] [Space W]
    (o x y : W) (a : ℝ) : Prop where
  chord_sq (r : I) : dist (chord o x r) (chord o y r) ^ 2 = r ^ 2 * (2 * a ^ 2)
  tangent_sq : tangent o x y ^ 2 = 2 * a ^ 2

/-- Claims including complementary coordinates in any chart.
Here moving notation:
`p` acts, so at target label x we read the retained part of p⁻¹ x.
For chart `d` isolating that part as second factor,
transported state is just the step tensored with cold.
And even permuting words, fixing that retained part at each site,
leaves the reading unchanged. -/
structure Heating : Prop where
  loss :
    dist (full C P K e c l t) (strip C P K e c h l t) ≤
      √(P.v / 2) * t * √(toll (Nat.card ιw) h)
  chart (X : Type) [Alphabet X] (p : Perm (X × Y))
    {A : Type} [Alphabet A] (d : X × Y ≃ A × Columns ιw (rest K h))
    (hd : ∀ x, (d x).2 = kept K e h (p.symm x)) :
    run (P.embed p) (raised C P K X e c h l t) =
      factor C P d (hallO _ _) (centerStep C P K ιw c h l t)
  fixed (X : Type) [Alphabet X] (p : Perm (X × Y))
    (g : ∀ i, Perm (P.row (X × Y) i))
    (ht : ∀ i x j, kept K e h (p.symm (g i x j)) = kept K e h (p.symm (x j))) :
    run (AdmissibleGate.perm g) (run (P.embed p) (raised C P K X e c h l t)) =
      run (P.embed p) (raised C P K X e c h l t)
  exact_split (X : Type) [Alphabet X] (p : Perm (X × Y))
    (hs : Independent K e h p) :
    let z := raised C P K X e c h l t
    Split (hallO _ _) z (run (P.embed p) z)
      (dist (hallO _ _) (strip C P K e c h l t))

end

class Heats : Prop extends OperatorBounds where
  heating {ι : Type} (C : PriceSystem ι) (P : Sites C.mood) [Digit]
    (ha : C.fire.Allows Digit.val) (hc : FlagTests.FlagTemplateLaws C)
    (K : Region) {ιw Y : Type} [Fintype ιw] [Alphabet Y]
    (e : Y ≃ Columns ιw K) (c : ℤ) (h : ℕ) {l t : ℝ}
    (hl : 0 ≤ l) (ht : l ≤ t) :
    Heating C P K e c h l t

lemma toll_mono [Digit] {d h D H : ℕ} (hd : d ≤ D) (hh : h ≤ H) :
    toll d h ≤ toll D H := by
  have := Real.log_nonneg (by exact_mod_cast Digit.prime.one_lt.le : (1 : ℝ) ≤ Digit.val)
  unfold toll
  gcongr

lemma uMac_convert {k : ℝ} (hk : 1 < k) (n : ℕ) :
    uMac k n = (√(2 ^ n / 2) * k) * √(log k) := by
  have pk : 0 < k := zero_lt_one.trans hk
  apply (sq_eq_sq₀ (uMac_pos hk n).le (by positivity)).mp
  rw [uMac_sq hk.le, mul_pow, mul_pow, sq_sqrt (by positivity),
    sq_sqrt (log_nonneg hk.le)]
  ring

/-- Explicit unit conversion for the loss bound. -/
lemma toll_convert [Digit] {d h D H : ℕ} (hd : d ≤ D) (hh : h ≤ H)
    {k t T r : ℝ} (hk : 1 < k) (ht : t ≤ k * T) (hT : 0 ≤ T)
    (n : ℕ) (hr : r ≤ √(2 ^ n / 2) * t * √(toll d h)) :
    r / uMac k n ≤ (T * √(toll D H)) * (1 / √(log k)) := by
  rw [div_le_iff₀ (uMac_pos hk _),
    uMac_convert hk]
  calc
    _ ≤ _ := hr
    _ ≤ √(2 ^ n / 2) * (k * T) * √(toll D H) := by
      have : 0 < k := zero_lt_one.trans hk
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _))
        (sqrt_le_sqrt (toll_mono hd hh)) (sqrt_nonneg _) (by positivity)
    _ = _ := by
      have : 0 < log k := log_pos hk
      field_simp

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates
