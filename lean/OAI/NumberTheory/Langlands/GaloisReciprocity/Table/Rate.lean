module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Blade
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Charge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Zoom
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.World
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Start

/-!
# The rate competition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Real (exp)
open Filter _root_.Topology

/-- Fixed interpolation problem, superscript r the desired normalized
length bound. Solve in any eligible campus. -/
structure Quest (t : Terrain) (R : Type) [CommRing R] where
  c : Nat.Primes → ℤ → R
  r : ℕ
  period : ∀ p ∈ t.good, ∀ j, c p (j+t.N) = c p j
  even : ∀ p ∈ t.good, ∀ j, c p (-j) = c p j
  diag : ∃ d, ∀ p ∈ t.good, c p 0 = d
  campus : Campus t → Prop
  world (W) : campus W → W.World
  seeds (m : ℕ) : ∃ k ≥ m, ∃ W, campus W ∧
    ∃ (d : W.Kiosk) (C : Chamber R k d.F.Single), C.Loaded d.toDesk c r

variable {t : Terrain} {R : Type} [CommRing R] {k : ℕ} {d : Desk t}

def Blade.goal (x : Blade R k d) (q e u : ℝ) : d.F.Single :=
  x.O.pos.ge u ⊓ x.C.test q 0 (e*q)

/-- Exponential mass scale, rate s and temperature q. -/
def price (s q : ℝ) : ℝ := exp (-(s*q/2))

lemma price_pos (s q) : 0 < price s q := Real.exp_pos _

lemma price_add (s t q) : price (s+t) q = price s q * price t q := by
  rw [price,add_mul,add_div,neg_add,Real.exp_add]; rfl

lemma price_ratio (s t q) : price s q / price t q = price (s-t) q :=
  (div_eq_iff (price_pos ..).ne').mpr (by rw [← price_add,sub_add_cancel])

lemma price_decay {q} (hq : Tendsto q late atTop) {s} (hs : 0 < s) :
    Tendsto (fun i => price s (q i)) late (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  exact tendsto_neg_atTop_atBot.comp
    ((hq.const_mul_atTop hs).atTop_div_const (by norm_num : (0:ℝ)<2))

variable (Q : Quest t R)

/-- Mass certificate over a sequence of blades; tests row zero
and offset at tolerance e q. Relative leakage tends to zero. -/
structure Cert (s : ℝ) (m : ℕ) (e : ℝ) where
  W : Campus t
  live : Q.campus W
  k : ℕ
  l : Set (Fin k)
  width : m ≤ l.ncard
  u : ℝ
  o : ℝ
  q : ℕ → ℝ
  pos (i) : 0 < q i
  tend : Tendsto q late atTop
  d : ℕ → W.Kiosk
  x : (i : ℕ) → Blade R k (d i).toDesk
  sharp (i) : (x i).Sharp Q.c Q.r l (q i) (o * q i)
  w : (i : ℕ) → (d i).F.Single
  flat (i) : (d i).Horiz (w i)
  mass : ∀ᶠ i in late, price (s + (2*u-o)) (q i) ≤ rk (w i)
  leak : Tendsto (fun i =>
    gap (w i) ((x i).goal (q i) e (u*q i)) / rk (w i)) late (𝓝 0)

def Quest.Can (s : ℝ) : Prop := ∀ m e, 0 < e → e ≤ 1 → Nonempty (Cert Q s m e)

namespace Cert
variable {Q} {s : ℝ} {m : ℕ} {e : ℝ} (c : Cert Q s m e)

def cost := s + (2*c.u-c.o)

def target (i : ℕ) := (c.x i).goal (c.q i) e (c.u*c.q i)

def err (i : ℕ) := gap (c.w i) (c.target i) / rk (c.w i)

lemma err_nonneg (i) : 0 ≤ c.err i := div_nonneg (gap_nonneg ..) (rk_nonneg ..)

lemma err_tend : Tendsto c.err late (𝓝 0) := c.leak

lemma cost_nonneg : 0 ≤ c.cost := by
  obtain ⟨i,h⟩ := c.mass.exists
  have le : price c.cost (c.q i) ≤ 1 :=
    h.trans ((rk_mono le_top).trans_eq (c.d i).F.len_one)
  rw [price,Real.exp_le_one_iff] at le
  exact nonneg_of_mul_nonneg_left (by linarith) (c.pos i)

include c in
lemma nonneg : 0 ≤ s := by
  by_contra! hs
  have d := price_decay c.tend (neg_pos.mpr hs)
  obtain ⟨i,h,e,r⟩ := (c.mass.and ((c.err_tend.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and (d.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))))).exists
  rw [err,gap,div_lt_iff₀ ((price_pos ..).trans_le h)] at e
  have k : rk (c.w i ⊓ c.target i) ≤ price (2*c.u-c.o) (c.q i) :=
    (rk_mono (inf_le_right.trans inf_le_left)).trans
      (((c.sharp i).bell.upper (c.d i).F.len_one _).trans_eq
        (by rw [price]; congr 1; ring))
  have r' := mul_lt_mul_of_pos_right r (price_pos (s + (2*c.u-c.o)) (c.q i))
  rw [← price_add, neg_add_cancel_left] at r'
  linarith

end Cert

lemma Quest.brink {s ρ} (s0 : Q.Can s) (hp : 0 < ρ) :
    ∃ t ≤ s, Q.Can t ∧ ∃ m e, 0 < e ∧ e ≤ 1 ∧ ¬Nonempty (Cert Q (t-ρ) m e) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/ρ)
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing s with
  | zero =>
    obtain ⟨c⟩ := s0 0 1 zero_lt_one le_rfl
    exact False.elim ((by simpa using hn : s < 0).not_ge c.nonneg)
  | succ n ih =>
    by_cases h : Q.Can (s-ρ)
    · push_cast at hn
      obtain ⟨t,ht,k⟩ := ih h (by linarith)
      exact ⟨t, by linarith, k⟩
    refine ⟨s, le_rfl, s0, ?_⟩
    simpa only [Quest.Can, not_forall, exists_prop] using h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
