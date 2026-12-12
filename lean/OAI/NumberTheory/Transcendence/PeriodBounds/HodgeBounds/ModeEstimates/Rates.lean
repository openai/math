module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.DimensionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Stub
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Depth
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Polish
public import OAI.NumberTheory.Transcendence.VolumeComparison.TickLevel
public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.BudgetTransfer


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation VolumeComparison Puiseux CompositeHeights
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
  {t : Tent V} {J : Type} {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
  {K : Type} [Field K] {ι : Type} {k η : ℝ} {n : ℕ}

open Filter AnnularComparison
open scoped BigOperators

namespace ModeEstimates

/-- Cap rate. -/
def tip (D N : ℕ) : ℝ := D + 2 * N + 2

def items (t : Tent V) (D N : ℕ) : List ℝ :=
  let z := tip D N
  let r := 8 * (D:ℝ) * ((N:ℝ) + 1)
  let s := 2 * r * (1 - Real.log t.c')
  [z, z + z + z * (z+1), z * (z * (z+1)), r, ((D:ℝ)+1)*r, s, D * s / (Real.log t.c' - Real.log t.c)]

/-- Uniform fee. -/
def fee (t : Tent V) (D N : ℕ) : ℕ :=
  ((items t D N).map (fun x => ⌈x⌉₊)).toFinset.sup id

lemma item_le (t : Tent V) (D N : ℕ) {x : ℝ} (hx : x ∈ items t D N) : x ≤ fee t D N :=
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (Finset.le_sup (f := id)
    (List.mem_toFinset.mpr (List.mem_map_of_mem hx))))

lemma tip_le (t : Tent V) (D N : ℕ) : tip D N ≤ fee t D N :=
  item_le _ _ _ List.mem_cons_self

omit [Digit] in
lemma two_le_tip (D N : ℕ) : 2 ≤ tip D N :=
  le_add_of_nonneg_left (by positivity)

lemma fee_pos (t : Tent V) (D N : ℕ) : 0 < fee t D N :=
  Nat.cast_pos (α := ℝ) |>.mp <| (by norm_num : (0:ℝ) < 2).trans_le
    ((two_le_tip D N).trans (tip_le ..))

omit [Digit] in
lemma d_tip (D N : ℕ) : D ≤ tip D N := by unfold tip; linarith
omit [Digit] in
lemma n_tip (D N : ℕ) : N ≤ tip D N := by unfold tip; linarith

lemma d_fee (t : Tent V) (D N : ℕ) : D ≤ fee t D N :=
  Nat.cast_le.mp ((d_tip D N).trans (tip_le ..))

lemma n_fee (t : Tent V) (D N : ℕ) : N ≤ fee t D N :=
  Nat.cast_le.mp ((n_tip D N).trans (tip_le ..))

variable {D : ℕ} {S : Bool → ℝ}

omit [Digit] in
lemma Fit.k_gt (h : Fit k η S D) : 1 < k := one_lt_two.trans_le h.two

omit [Digit] in
lemma Fit.k_pos (h : Fit k η S D) : 0 < k := zero_lt_one.trans h.k_gt

omit [Digit] in
lemma Fit.depths (h : Fit k η S D) {P : ℝ} (hp : D ≤ P) (j : Bool) :
    S j ∈ Set.Icc (S true) (P*k) := by
  have hi := h.high.trans (mul_le_mul_of_nonneg_right hp h.k_pos.le)
  cases j
  · exact ⟨h.order, hi⟩
  · exact ⟨le_rfl, h.order.trans hi⟩

end ModeEstimates
namespace ArithmeticGates

variable {N D : ℕ} {X : ℝ} {q : ArithmeticGates t l}

/-- SpectatorFieldCosts for all sufficiently inclusive fields. -/
def Letters (q : ArithmeticGates t l) (N : ℕ) (X : ℝ) (fixed : Finset (Option Nat.Primes)) : Prop :=
  ∃ P : Finset qbar, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
    ↑P ⊆ Set.range φ → ∃ r : q.Receipt φ N X, Tariff a t φ r.price N X fixed

namespace Receipt

variable [NumberField K] {φ : K →+* qbar} (r : q.Receipt φ N X)

def deposit : ℝ := max (∑' v, (𝔼 σ, r.wage.b v σ)) r.W

end Receipt
end ArithmeticGates

namespace ModeEstimates

/-- Pointwise budget. For application to Concentration, use cap; for Job.Setup
etc., use pit and total. -/
structure Rates [NumberField K] {E : Bool → ℕ+} {k : ℝ} (hk : 2 ≤ k)
    (n i : ℕ) (P X : ℝ) (S : Bool → ℝ) (A : ℝ) (s : GrowthBudget K E) : Prop where
  cap : Concentration.Cap (tickLevel hk n i) P X (S true) A E S s
  pit : VolumeComparison.tick i * s.pit S ≤ P * signal k n
  total : 1/k + s.delta (VolumeComparison.tick i) (signal k n) S ≤ P * (X / S true)

/-- Annular fees. -/
structure Soft (c : PairedAnnuli) (P k η : ℝ) (n : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  rad : A ≤ P * (η/k) * uMac k n
  slip : c.slip A ≤ P * (η/k) * uMac k n
  loss : c.loss A ≤ P * η * uMac k n
  cheap : c.allowance A ≤ P * η * uMac k n
  rough : c.allowance A ≤ P * signal k n

end ModeEstimates

open ModeEstimates

class Stave : Prop where
  choir : Choir
  staff : Concentration.Staff
  letters [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {t : Tent V} {J : Type} {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {q : ArithmeticGates t l} {E : Encore t I} {k X : ℝ} {D N : ℕ} {P : Finset (Option Nat.Primes)}
    (h : q.HodgeEstimate E k D N X P) (hn : 0 < N) (hx : 1 ≤ X) : q.Letters N X P
  rates [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {t : Tent V} {J : Type} {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {K : Type} [Field K] [NumberField K] {q : ArithmeticGates t l} {φ : K →+* qbar}
    {k η X : ℝ} {D N : ℕ} {E : Bool → ℕ+} {S : Bool → ℝ}
    (r : q.Receipt φ N X) (hf : ModeEstimates.Fit k η S D) (hs : 0 < S true) (n : ℕ)
    (he : E = mesh q.e) :
    ∀ᶠ i in atTop, Rates hf.two n i (ModeEstimates.fee t D N) X S r.deposit (r.sale k η n E i)
  soft [Digit] {V : Chapel} {t : Tent V} {S : Bool → ℝ} {D : ℕ}
    {k η J : ℝ} (hd : Depth t S) (hf : ModeEstimates.Fit k η S D)
    (N n : ℕ) (hj : 0 ≤ J) (hl : J ≤ D) (v : t.Eye) (e : ℕ+) :
    Soft (hd.annulusPair v e) (ModeEstimates.fee t D N) k η n (ModeEstimates.rad J N k η n)
  fuelDecay {k η : ℝ} (hk : 1 < k) (he : 0 < η) (n : ℕ) (F : ThermalInput) (W : ℝ)
    {N : ℝ} (hN : 0 < N) :
    ∃ c, 0 < c ∧ ∀ᶠ i in F.b.U, W - count k η n F.B i / N ≤ -c / F.b.t i
  fuelGrowth {k η : ℝ} (hk : 1 < k) (he : 0 < η) (n : ℕ) (F : ThermalInput) (W : ℝ)
    {N J : ℝ} (hN : 0 ≤ N) (hJ : 0 ≤ J) (hF : At F J) :
    ∀ᶠ i in F.b.U, N * count k η n F.B i + W ≤ ModeEstimates.rad J N k η n / F.b.t i
  tickGrowth {k η : ℝ} (hk : 1 < k) (he : 0 < η) (n : ℕ) (W : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∀ᶠ b in atTop, VolumeComparison.tick b * (N * count k η n Nat.succ b + W) ≤ ModeEstimates.rad 1 N k η n

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
