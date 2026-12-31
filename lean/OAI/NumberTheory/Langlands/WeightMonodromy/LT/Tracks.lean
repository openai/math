module

import OAI.NumberTheory.Langlands.Body.BodyEstimates
public import OAI.NumberTheory.Langlands.Panel.EvalTools
public import OAI.NumberTheory.Langlands.Panel.PanelBundle
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Lane
public import OAI.NumberTheory.Langlands.RowsFrame

/-!
# Tracks in panel layouts

Finite quantitative operations on one-panel tape axes.
`FrameRule` asks for a support inequality on both sides, the
second side augmented by the negative full-tape point `back`.

A `Ready`-to-use setting entails coarse small-error bounds, enough
for pole detection. For height growth we need different calibration,
hence keep the frame rule separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {a b n : ℕ} (c : Codec E K) (R : Rows G K)

open Panel

/-- A coupling certifying a fee for edges without cheap angles
(numerator budget D', denominator budget L'). -/
def Coupled (n : ℕ) (η : ℝ) {X : C} {ι : Type}
    (U V : Layout X ι) (g h : ι → G) (L' D' fee : ℝ) : Prop :=
  ∃ (W : Layout X (ι × ι)) (good : ι × ι → Prop), W.Fine η ∧
    W.Refines (len C) U Prod.fst (η ^ 4) ∧ W.Refines (len C) V Prod.snd (η ^ 4) ∧
    (len C).sb (W.split.part {i | ¬good i}) ≤ fee ∧
    ∀ i, good i → CheapWord c (red n (R.coeff (h i.2 * (g i.1)⁻¹))) L' D'

section Tracks

variable (P : Panel (Tape R n) C D) (X : C)

def stop (hb : b ≤ n) := P.book X (front c R hb).point

def back := P.book X (BookPoint.const (-1))

variable {X} {ι : Type}

def low (hb : b ≤ n) (L : Layout X ι) (g : ι → G) :=
  P.eval L (fun i => (erase c R hb (g i)).negPoint)

def high (hb : b ≤ n) (L : Layout X ι) (g : ι → G) :=
  P.eval L (fun i => (glance c R hb (g i)).point)

def Cap (A : ℝ) : Prop :=
  √(P.rate * width R n) ≤ A

end Tracks

/-- A frame robust to label variation across layout blocks. -/
def Placed (k : ℕ) (d : G → R.ι → K) {ι : Type} (g : R.ι → ι → G) :=
  ∃ h : R.ι → G, ApproxBasis (d ∘ h) k ∧ ∀ i j, R.Congr (k+1) (g i j) (h i)

/-- Uniform frame support estimates at precision k.
Target quantitative dependence: after removing the layout fee,
the bound has no dependence on tape depth. -/
def FrameRule (k : ℕ) (F : ℝ) : Prop :=
  ∀ {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    [Abel D] [Measured D] [LengthComplete D] {b n : ℕ} (hb : b ≤ n)
    (P : Panel (Tape R n) C D) {X : C} {A η : ℝ}, Cap R P A → 0 < η →
  ∀ {ι : Type} [Finite ι] (L : R.ι → Layout X ι), (∀ i, (L i).Fine (η^2)) →
  ∀ (g : R.ι → ι → G) z, let err := F * (√P.rate + η * A) * dist z 0
    (Placed R k R.col g →
      (∑ i, pairing (low c R P hb (L i) (g i)) z) +
        pairing (stop c R P X hb) z ≤ err) ∧
    (Placed R k R.row g →
      ((∑ i, pairing (high c R P hb (L i) (g i)) z) + pairing (back R P X) z) +
        pairing (stop c R P X hb) z ≤ err)

namespace Cap

variable {R} {P : Panel (Tape R n) C D} {A : ℝ}
omit [LengthComplete C] [LengthComplete D]

lemma nonneg (h : Cap R P A) : 0 ≤ A := (sqrt_nonneg _).trans h

lemma amp (h : Cap R P A) {z}
    (hz : z.energy ≤ log (Nat.card (Tape R n))) : P.amp z ≤ A := by
  rw [log_tape] at hz
  exact (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hz P.rate_nonneg)).trans h

lemma reading (h : Cap R P A) (r : Reading (Tape R n)) :
    P.amp r.point ≤ A := h.amp (read_bound _)

lemma calm_low (h : Cap R P A) (hb : b ≤ n) {ι : Type} (g : ι → G) :
    P.Calm (fun i => (erase c R hb (g i)).negPoint) A :=
  ⟨h.nonneg, fun _ => h.amp (neg_bound _)⟩

lemma calm_high (h : Cap R P A) (hb : b ≤ n) {ι : Type} (g : ι → G) :
    P.Calm (fun i => (glance c R hb (g i)).point) A :=
  ⟨h.nonneg, fun _ => h.reading _⟩

lemma back (h : Cap R P A) : P.amp (BookPoint.const (-1)) ≤ A := by
  apply h.amp
  rw [← Reading.negPoint_bot]
  exact neg_bound _

end Cap

omit [LengthComplete C] in
lemma stop_energy [BookAPI] (P : Panel (Tape R n) C D) (X : C) (hb : b ≤ n) :
    dist (stop c R P X hb) 0 ^ 2 = len C X * P.rate * width R b := by
  rw [stop, Book.dist_zero_sq, book_rate, Reading.energy_point, front_mass]

/-- Ready-to-play tracks with both frame estimates and
nearly toll-free crossings at cheap angles. -/
structure Ready (P : Panel (Tape R n) C D) (k b : ℕ) (L ε A η : ℝ) : Prop where
  sparse : P.Sparse
  unit : P.rate * (b * bps K) = 1
  cap : Cap R P A
  bn : b ≤ n
  L0 : 0 ≤ L
  pos : 0 < ε
  one : 1 ≤ A
  eta : 0 < η
  eta_one : η ≤ 1
  small : η ^ 4 ≤ ε
  copy : evalConst * η * A ≤ ε
  toll : 2001 * evalConst * η * A * A ≤ ε
  frame : ∃ F, FrameRule c R k F ∧ F * (√P.rate + η * A) ≤ ε
  lanes : ∃ T, 0 ≤ T ∧ Tile.Cross.{0} T ∧ P.rate * laneFee c R T b n ≤ ε
  cheap : P.rate * goodFee c L ≤ ε
  carry : P.rate * log c.carry ≤ ε

namespace Ready

variable {R c} {P : Panel (Tape R n) C D} {k : ℕ} {L ε A η : ℝ}
  (s : Ready c R P k b L ε A η)

include s

variable [BookAPI]

section
omit [LengthComplete C]

lemma energy {X : C} (lenX : len C X = 1) :
    dist (stop c R P X s.bn) 0 ^ 2 = Fintype.card R.ι := by
  rw [stop_energy, lenX, one_mul, width, mul_left_comm, s.unit, mul_one]

private lemma spot (g h : G) (Y : C) {V : ℝ}
    (gain : P.rate * (Tile.word c s.bn).gain (Tile.word c s.bn)
      (red n (R.coeff (h * g⁻¹))) ≤ V) :
    |pairing (P.book Y (erase c R s.bn g).negPoint)
      (P.book Y (glance c R s.bn h).point)| ≤ len C Y * (ε + V) := by
  obtain ⟨T, hT, cross, fee⟩ := s.lanes
  have e := lane c R hT cross s.bn s.bn g h (P.book Y) (s.sparse Y)
  rw [book_rate, mul_assoc, mul_assoc] at e
  rw [mul_add]
  have yp := (len C).nonneg Y
  have aux {x y a b : ℝ} (h : |x+y| ≤ a) (hy : y ≤ b) (h0 : 0 ≤ y) :
      |x| ≤ a+b := by rw [abs_le] at *; constructor <;> linarith
  exact aux (e.trans (mul_le_mul_of_nonneg_left fee yp))
    (mul_le_mul_of_nonneg_left gain yp)
    (mul_nonneg yp (mul_nonneg P.rate_nonneg (Body.drift_nonneg ..)))

end

variable [EvalAPI] {X : C} {ι : Type} [Fintype ι]
  {U V : Layout X ι}

lemma pair_back (hU : U.Fine η) (lenX : len C X = 1) (g : ι → G) :
    1 - 2*ε ≤ pairing (low c R P s.bn U g) (back R P X) := by
  have t := P.eval_pair_book_ge (U := 1) zero_le_one hU
    (s.cap.calm_low c s.bn g) s.cap.back (fun i Y => by
      rw [erase_pair_back, book_rate, mul_assoc, s.unit])
  rw [lenX] at t
  unfold low back
  linarith [s.small, s.toll]

lemma pair_lane (hU : U.Fine η) (hV : V.Fine η) {g h : ι → G} {fee}
    (hc : Coupled c R n η U V g h L L fee) :
    |pairing (low c R P s.bn U g) (high c R P s.bn V h)| ≤ 35*ε + fee := by
  obtain ⟨W, good, hW, fst, snd, bad, cheap⟩ := hc
  refine (P.eval_pair_bad hW hU hV fst snd (s.cap.calm_low c s.bn g)
    (s.cap.calm_high c s.bn h) (add_nonneg s.pos.le s.pos.le) zero_le_one bad
    (fun i Y => ?_) (fun i Y e => ?_)).trans (by linarith [s.toll])
  · rw [add_assoc]
    apply s.spot
    refine (mul_le_mul_of_nonneg_left (default_gain ..) P.rate_nonneg).trans ?_
    rw [defaultFee, mul_add, s.unit]
    linarith [s.carry]
  · exact s.spot _ _ _ ((mul_le_mul_of_nonneg_left (cheap_gain c s.bn s.bn s.L0
      (by simpa using cheap i e)) P.rate_nonneg).trans s.cheap)

omit [BookAPI] [EvalAPI]

omit [LengthComplete C] in
lemma fine {ι : Type} {L : Layout X ι} (h : L.Fine (η^2)) : L.Fine η := h.of_sq s.eta

omit [LengthComplete C] in
lemma split {ι : Type} (lenX : len C X = 1) (S : Split X ι) :
    S.layout.Fine (η^2) :=
  Layout.Fine.split S (pow_pos s.eta _) (pow_le_one₀ s.eta.le s.eta_one) (by linarith)

lemma low_support {L : R.ι → Layout X ι} (h : ∀ i, (L i).Fine (η^2))
    {g : R.ι → ι → G} (hg : Placed R k R.col g) (z) :
    (∑ i, pairing (low c R P s.bn (L i) (g i)) z) +
      pairing (stop c R P X s.bn) z ≤ ε * dist z 0 := by
  obtain ⟨_, frame, fee⟩ := s.frame
  exact ((frame s.bn P s.cap s.eta L h g z).1 hg).trans
    (mul_le_mul_of_nonneg_right fee dist_nonneg)

lemma high_support {L : R.ι → Layout X ι} (h : ∀ i, (L i).Fine (η^2))
    {g : R.ι → ι → G} (hg : Placed R k R.row g) (z) :
    (∑ i, pairing (high c R P s.bn (L i) (g i)) z) +
      pairing (back R P X) z + pairing (stop c R P X s.bn) z ≤ ε * dist z 0 := by
  obtain ⟨_, frame, fee⟩ := s.frame
  exact ((frame s.bn P s.cap s.eta L h g z).2 hg).trans
    (mul_le_mul_of_nonneg_right fee dist_nonneg)

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
