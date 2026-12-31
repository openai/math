module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Chain
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Meter.MeterLaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Registers.Sound
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PairMobility
public import OAI.NumberTheory.Langlands.Panel.PanelSplit
public import OAI.NumberTheory.Langlands.SplitGate

/-!
# Score stage, precision tuning and unit evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance

set_option autoImplicit false

open Real Meter RankMotion Registers

structure Tune (n d : ℕ) (B ρ ε : ℝ) : Prop where
  cutoff : 0 < B
  eps : 0 < ε
  pos : 0 < ρ
  slack : ((d:ℝ) + 1) * ρ ≤ Meter.slack n
  tol : 4 * ρ ≤ Meter.tol n n
  fuzz : ρ ≤ Meter.fuzz n
  clip : 4 / B ≤ ρ
  tiny : 400 * ε ≤ ρ ^ 2
  rank : 8 * B ^ 2 * (((d:ℝ)+1) * (2 * ε)) ≤ ρ ^ 2
  mobile : ∃ δ, ε ≤ δ ∧ PairAccuracy B ((d+1)+n) (1/128) δ

theorem tune (pm : PairMobility) (n d : ℕ) :
    ∃ B ρ ε, Tune n d B ρ ε := by
  have s := slack_pos n
  have t := tol_pos n n
  have f := fuzz_pos n
  let ρ := min (min (slack n / (d+1)) (tol n n / 4)) (fuzz n)
  have r : 0 < ρ := by unfold ρ; positivity
  let B := 4 / ρ
  have b : 0 < B := by unfold B; positivity
  obtain ⟨δ,dpos,acc⟩ := pm b.le ((d+1)+n) (1/128) (by norm_num)
  let ε := min (min (ρ^2 / 400) (ρ^2 / (8 * B^2 * (d+1) * 2))) δ
  refine ⟨B,ρ,ε, b, by unfold ε; positivity, r, ?_, ?_, min_le_right .., ?_, ?_, ?_,
    δ, min_le_right .., acc⟩
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact (min_le_left ..).trans (min_le_left ..)
  · rw [mul_comm, ← le_div_iff₀ (by norm_num)]
    exact (min_le_left ..).trans (min_le_right ..)
  · unfold B
    field_simp
    exact le_rfl
  · rw [mul_comm, ← le_div_iff₀ (by norm_num)]
    exact (min_le_left ..).trans (min_le_left ..)
  · rw [← mul_assoc, ← mul_assoc, mul_comm, ← le_div_iff₀ (by positivity)]
    exact (min_le_left ..).trans (min_le_right ..)

variable {k : ℕ} {Y : Type}
    {A D : Ac.{0}} [Abel A] [Measured A] [Abel D] [Measured D] [LengthComplete D]

structure Stage (n d : ℕ) (B ρ ε : ℝ) [NeZero k] [Finite Y]
    (P : Panel (Ω k Y) A D) (obj : A) : Prop extends Tune n d B ρ ε where
  hn : 0 < n
  rate : P.rate * log k = 1
  bits : P.rate * log (Nat.card (Ω k Y)) ≤ n / 2
  norm : len A obj = 1
  sparse : ∀ L, (P.book L).Sparse

variable (P : Panel (Ω k Y) A D) (obj : A)

def unit := P.book obj (X k Y)
def joint := P.book obj (J k Y)
def opp := P.book obj (C k Y)
def full := P.book obj (F k Y)

def cap {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (B : ℝ) (s : Score2 L) :=
  (s ⊔ Score2.constant (-B)) ⊓ Score2.constant B

variable {n d : ℕ}

section

variable {V : BandID n d → Type} [∀ b, Fintype (V b)] [AddCommGroup Y]

def move (t : Sigma V → Y → ZMod k) (s : Sigma V → Y) (v : Sigma V) :=
  shift (amount (t v) (s v))

variable {obj} (c : Chart obj V) (t : Sigma V → Y → ZMod k) (s : Sigma V → Y)

def jaw (i : Fin n) (j : Fin (d+1)) :=
  P.splitGate (c (i,j)) (fun v => move t s ⟨_,v⟩)

def row (i : Fin n) :=
  route (jaw P c t s i) (unit P obj) (List.finRange _)

end

namespace Stage

variable {P obj}

variable {B ρ ε : ℝ} [NeZero k] [Finite Y]
    [Panel.BookAPI] (H : Stage n d B ρ ε P obj)

include H

lemma bookRate : (P.book obj).rate = P.rate := by
  rw [P.book_rate, H.norm, one_mul]

lemma unit_norm : dist (unit P obj) 0 = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, ← pairing_self, unit, X,
    Book.pairing_point, H.bookRate, u_dot]
  simp [u, H.rate]

lemma joint_norm : dist (joint P obj) 0 ≤ 2 := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num), ← pairing_self, joint, J,
    Book.pairing_point, H.bookRate, j_dot, mul_left_comm, H.rate]
  norm_num

lemma full_norm [Nonempty Y] : dist (full P obj) 0 ^ 2 ≤ n / 2 := by
  rw [← pairing_self, full, F, Book.pairing_point, H.bookRate, Page.dot_one_one]
  exact H.bits

lemma fit : pairing (unit P obj) (full P obj) = 1 := by
  rw [unit, X, full, F, Book.pairing_point, H.bookRate, u_dot, Pi.one_apply,
    mul_one, H.rate]

lemma off : pairing (unit P obj) (opp P obj) = 0 := by
  rw [unit, X, opp, C, Book.pairing_point, H.bookRate, u_dot]
  simp [v]

omit H [NeZero k] [Finite Y] [Panel.BookAPI] in
lemma split : unit P obj = joint P obj + opp P obj := by
  rw [unit, X, joint, J, opp, C, ← Score2.coneAdd_eq, ← Book.map_point_add]
  simp

lemma row_norm {V : BandID n d → Type} [∀ b, Fintype (V b)] [AddCommGroup Y]
    {c : Chart obj V} {t : Sigma V → Y → ZMod k} {s : Sigma V → Y} (i : Fin n) :
    dist (row P c t s i) 0 = 1 := by
  rw [row, route_size, H.unit_norm]

variable [Panel.SplitAPI]
omit [Panel.BookAPI]

lemma unit_cap : dist (unit P obj) (cap B (unit P obj)) ≤ ρ := by
  apply (Panel.SplitAPI.clip P obj (page k Y) u (B := 2) (by norm_num) ?_ H.cutoff).trans
  · rw [H.norm, sqrt_one, one_mul, show (2:ℝ)*2 = 4 by norm_num]
    exact H.clip
  · rw [u_dot]
    norm_num [u, H.rate]

lemma joint_cap : dist (joint P obj) (cap B (joint P obj)) ≤ ρ := by
  apply (Panel.SplitAPI.clip P obj (page k Y) (u+v) (B := 2) (by norm_num) ?_ H.cutoff).trans
  · rw [H.norm, sqrt_one, one_mul, show (2:ℝ)*2 = 4 by norm_num]
    exact H.clip
  · rw [j_dot, mul_left_comm, H.rate, mul_one]

end Stage

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (x : Score2 L)

lemma cap_range {B} (h : 0 ≤ B) : (cap B x).InRange (-B) B :=
  ⟨le_inf le_sup_right (Score.constant_mono (neg_le_self h)), inf_le_right⟩

lemma ge_cap (B t : ℝ) :
    (cap B x).ge t = if t ≤ B then (if t ≤ -B then ⊤ else x.ge t) else ⊥ := by
  change ((x.toScore ⊔ Score.constant (-B)) ⊓ Score.constant B).ge t = _
  rw [Score.ge_inf, Score.ge_sup, Score.ge_constant, Score.ge_constant]
  split_ifs <;> simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance
