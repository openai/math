module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Rate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.BaseRate

/-!
# Fix parameters for a finite fusion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {t : Terrain} {R : Type} [CommRing R] (Q : Quest t R)

namespace Quest

def K := Nat.card R ^ Q.r + 1

abbrev Row := WX R Q.K
def b := Nat.card Q.Row

def groups (B : ℕ) := 2*Q.b*B + 1

/-- Length gap at r and zero. -/
def jump : ℝ :=
  min 1 (min (Real.log 2 / Real.log (Nat.card R))
    (Real.log Q.K / Real.log (Nat.card R) - Q.r))

lemma jump_le : Q.jump ≤ 1 := min_le_left ..

variable [Finite R]

lemma b_pos : 0 < Q.b := Nat.card_pos

variable [Nontrivial R]

lemma jump_pos : 0 < Q.jump := by
  have h := log_card_pos R
  refine lt_min zero_lt_one (lt_min (div_pos (Real.log_pos (by norm_num)) h)
    (sub_pos.mpr ((lt_div_iff₀ h).mpr ?_)))
  rw [← Real.log_pow, ← Nat.cast_pow]
  apply Real.log_lt_log (by exact_mod_cast pow_pos (Nat.card_pos (α:=R)) Q.r)
  exact_mod_cast Nat.lt_succ_self _

lemma jump_zero (M : Type) [Finite M] [Nontrivial M] :
    Q.jump ≤ nlen R M :=
  (min_le_right ..).trans ((min_le_left ..).trans (div_le_div_of_nonneg_right
    (Real.log_le_log (by norm_num) (by exact_mod_cast Finite.one_lt_card))
    (log_card_pos R).le))

lemma jump_r {M : Type} (h : Q.K ≤ Nat.card M) :
    Q.r + Q.jump ≤ nlen R M := by
  rw [← le_sub_iff_add_le']
  exact (min_le_right ..).trans ((min_le_right ..).trans (tsub_le_tsub_right
    (div_le_div_of_nonneg_right (Real.log_le_log (by unfold K; positivity)
      (by exact_mod_cast h)) (log_card_pos R).le) _))

end Quest

/-- Near-optimal rate certificate and finite parameters. -/
structure Tune where
  B : ℕ
  bp : 0 < B
  wide : 2*(Q.r+3) ≤ B*Q.jump
  ρ : ℝ
  rp : 0 < ρ
  small : Q.groups B * ρ < Q.jump / 5
  s : ℝ
  low : s ≤ Q.r + 2
  m : ℕ
  eps : ℝ
  stuck : ¬Nonempty (Cert Q (s-ρ) m eps)
  e : ℝ
  ep : 0 < e
  few : 3*e ≤ eps
  tiny : 32*Q.b*e ≤ Q.jump
  c : Cert Q s (m+Q.K) e
  n : ℕ
  np : 0 < n
  H : ℝ
  hp : 0 < H
  ceiling : (Q.groups B * n : ℕ) * (c.cost+ρ) < H^2
  misses : Q.b * (H+1) ≤ n*e

private lemma ceiling {e b : ℝ} (he : 0 < e) (hb : 0 < b) (D : ℕ) (T : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃ H : ℝ, 0 < H ∧
      (D*n : ℕ)*T < H^2 ∧ b*(H+1) ≤ n*e := by
  let u := e / (2*b)
  have p : 0 < u := by unfold u; positivity
  have r : 2*b*u = e := mul_div_cancel₀ _ (by positivity)
  obtain ⟨n,h⟩ := exists_nat_gt (max (1/u) (D*T/u^2))
  have np : 0 < (n:ℝ) := lt_trans (by positivity) ((max_lt_iff.mp h).1)
  rw [max_lt_iff,div_lt_iff₀ p,div_lt_iff₀ (by positivity)] at h
  refine ⟨n, by exact_mod_cast np, n*u, by positivity, ?_,?_⟩
  · push_cast
    linarith [mul_lt_mul_of_pos_left h.2 np]
  · rw [← r]
    linarith [mul_lt_mul_of_pos_left h.1 hb]

lemma Quest.tune [Finite R] [Nontrivial R] : Nonempty (Tune Q) := by
  have j := Q.jump_pos
  have b : 0 < (Q.b:ℝ) := by exact_mod_cast Q.b_pos
  obtain ⟨B,hB⟩ := exists_nat_gt (2*(Q.r+3)/Q.jump)
  have bp := lt_trans (by positivity) hB
  rw [div_lt_iff₀ j] at hB
  have gp : 0 < (Q.groups B : ℝ) := by unfold Quest.groups; positivity
  obtain ⟨ρ,rp,rs⟩ := exists_between (show (0:ℝ) < Q.jump/5 / Q.groups B by positivity)
  rw [lt_div_iff₀' gp] at rs
  obtain ⟨s,low,can,m,eps,p,p',stuck⟩ := Q.brink Q.enter rp
  obtain ⟨e,ep,es⟩ := exists_between
    (show (0:ℝ) < min (eps/3) (Q.jump/(32*Q.b)) by positivity)
  rw [lt_min_iff, lt_div_iff₀' (by norm_num), lt_div_iff₀' (by positivity)] at es
  obtain ⟨c⟩ := can (m+Q.K) e ep (by linarith)
  obtain ⟨n,np,H,hp,hc,mi⟩ := ceiling ep b (Q.groups B) (c.cost+ρ)
  exact ⟨⟨B,by exact_mod_cast bp,hB.le,ρ,rp,rs,s,low,m,eps,stuck,
    e,ep,es.1.le,es.2.le,c,n,np,H,hp,hc,mi⟩⟩

namespace Tune
variable {Q} (a : Tune Q)

/-- Leaves per block. -/
def L := a.B * a.n
/-- Leaves in main part (two halves of b blocks each). -/
def M := 2*Q.b*a.L
/-- Total, including n in reserve. -/
def N := Q.groups a.B * a.n
/-- Total exponent nearly covering the optimized chamber. -/
def T : ℝ := a.N * (a.c.cost + a.ρ)

lemma total : a.N = a.M + a.n := by
  unfold N M L Quest.groups
  rw [add_mul,one_mul,mul_assoc (2*_)]

lemma Lp : 0 < a.L := Nat.mul_pos a.bp a.np

lemma Np : 0 < a.N := a.total ▸ Nat.add_pos_right _ a.np

lemma ceilT : a.T < a.H^2 := a.ceiling

lemma Tp : 0 < a.T := mul_pos (by exact_mod_cast a.Np)
  (add_pos_of_nonneg_of_pos a.c.cost_nonneg a.rp)

variable [Finite R]

omit [Finite R] in
lemma nl : a.n ≤ a.L := Nat.le_mul_of_pos_left _ a.bp

lemma lm : a.L ≤ a.M := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) Q.b_pos)

lemma Mp : 0 < a.M := a.Lp.trans_le a.lm

omit [Finite R] in
lemma tcost : a.N * a.c.cost < a.T :=
  mul_lt_mul_of_pos_left (lt_add_of_pos_right _ a.rp) (by exact_mod_cast a.Np)

/-- Threshold slack covers arbitrary b misses on main. -/
lemma miss : Q.b * (a.H+1) + a.M*(2*a.e) ≤ a.M*a.eps :=
  calc
    _ ≤ a.M*a.e + a.M*(2*a.e) := add_le_add_left (a.misses.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast a.nl.trans a.lm) a.ep.le)) _
    _ = a.M * (3*a.e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a.few (by positivity)

lemma tiny' : 32*a.e ≤ Q.jump :=
  le_trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left a.ep.le (by exact_mod_cast Q.b_pos)) (by norm_num)) a.tiny

lemma slack : Q.b*(2*a.e + 3*a.e) + a.e ≤ Q.jump/4 := by
  linarith [a.tiny',a.tiny,a.ep]

/-- Expense bound to improve offset at one node. u,v increments (units q). -/
def Gain (u v : ℝ) : Prop := a.n*(Q.r+2+Q.jump/2) ≤ 2*u-v

omit [Finite R] in
lemma gain_reserve {l : ℝ} (h : Q.r+2+Q.jump ≤ l) :
    a.Gain (a.n*(l - Q.jump/4)) (a.n*l) := by
  unfold Gain
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a.n)]

lemma gain_main {l : ℝ} (h : Q.jump ≤ l) :
    a.Gain (a.L*(l - 6*a.e)) (a.L*l) := by
  have f := mul_le_mul_of_nonneg_left
    (show Q.jump ≤ 2*(l-12*a.e) by linarith [a.tiny',a.ep])
    (Nat.cast_nonneg a.B)
  have h' : Q.r+2+Q.jump/2 ≤ a.B*(l-12*a.e) := by linarith [a.wide,Q.jump_le]
  unfold Gain L
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg a.n)]

omit [Finite R] in
lemma improved {u v} (h : a.Gain u v) :
    a.T < a.M*(a.s - a.ρ) + (2*(a.N*a.c.u + u) - (a.N*a.c.o + v)) := by
  have h1 := mul_le_mul_of_nonneg_left a.low (Nat.cast_nonneg a.n)
  have h2 : a.N*a.ρ < a.n*(Q.jump/5) := by
    rw [N,Nat.cast_mul,mul_right_comm,mul_comm]
    exact mul_lt_mul_of_pos_left a.small (by exact_mod_cast a.np)
  have h3 := mul_nonneg (Nat.cast_nonneg a.n) a.rp.le
  have h4 := mul_nonneg (Nat.cast_nonneg a.N) a.rp.le
  unfold T Cert.cost
  rw [a.total,Nat.cast_add] at h2 h4 ⊢
  unfold Gain at h
  linarith

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
