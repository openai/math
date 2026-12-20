module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real
namespace Iterate

lemma exp_step (y : ℝ) : 2*exp (-(y+1)) ≤ exp (-y) := by
  calc
    _ ≤ exp 1 * exp (-(y+1)) := by gcongr; linarith [add_one_le_exp (1:ℝ)]
    _ = _ := by rw [← exp_add]; congr 1; ring

variable {C p X K M y d G : ℝ} {R : Region}

/-- Single soft update fee, both during descent and while forcing a clip. -/
lemma softFee (h : Large C y) (hd : d ≤ C*(5*(y+1))) :
    exp (-(5*y))*(2+d) ≤ exp (-4*y) := by
  obtain ⟨ci,cy,ten,rate⟩ := h
  have y1 : 1 ≤ y := by linarith
  have bd : 2+d ≤ exp y := by
    calc
      _ ≤ 2 + y*(5*(y+1)) := add_le_add le_rfl (hd.trans (by gcongr))
      _ ≤ y^3 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr ten)]
      _ ≤ y^20 := by gcongr; decide
      _ ≤ _ := rate
  calc
    _ ≤ exp (-(5*y))*exp y := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma downStep (h : Large C y) (law : Soft R p C)
    (r : Reach R (X+p+2*exp (-(y+1))) (C*(5*(y+1)))) :
    Reach R (X+p+2*exp (-y)) (C*(5*y)) := by
  have hg : C ≤ 5*y := by linarith [h.cy,h.ten]
  apply (r.soft law h.ci hg).mono _ le_rfl
  have : exp (-4*y) ≤ exp (-y) := exp_le_exp.mpr (by linarith [h.ten])
  linarith only [softFee h le_rfl,this,exp_step y]

/-- Start from arbitrarily far up if necessary. Each softer step pays
exponentially little; upon arrival at G the deficit is controlled. -/
lemma down (big : ∀ y ≥ G, Large C y) (hp : exp (-G) ≤ p) (hx : 0 ≤ X) (hk : 1 ≤ K)
    (seed : Seed R X K) (law : Soft R p C) :
    Reach R (X+3*p) (C*(5*G)) := by
  let P (y : ℝ) := Reach R (X+p+2*exp (-y)) (C*(5*y))
  have ci := (big G le_rfl).ci
  have hG := (big G le_rfl).ten
  have desc (n : ℕ) : P (G+n) → P G := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact fun h => ih (downStep (big _ (by simp)) law h)
  obtain ⟨d,r⟩ := seed.precise hk hx ((exp_pos _).trans_le hp)
  obtain ⟨n,hn⟩ := exists_nat_gt d
  have atG : P G := by
    apply desc n
    exact r.mono (by simp; positivity) (by nlinarith)
  exact Reach.mono atG (by linarith) le_rfl

/-- Minimize deficit subject to a sloping cost budget. A soft step at a
near minimizer either gives a good clip, or can reduce deficit by a fixed
amount (impossible). -/
lemma clip (big : ∀ y ≥ G, Large C y) (hp : exp (-G) ≤ p) (hx : 0 ≤ X) (hk : 1 ≤ K)
    (seed : Seed R X K) (law : Soft R p C) :
    Reach R (X + (4 + 10*C*G)*p) (exp (-2*G)) := by
  have h := big G le_rfl
  have hG := h.ten
  have hp0 : 0 < p := (exp_pos _).trans_le hp
  let cost d := X + 3*p + p*(C*(5*G)-d)
  let S := {d | d ≤ C*(5*G) ∧ Reach R (cost d) d}
  have ne : S.Nonempty := ⟨_, le_rfl, by simpa [cost] using down big hp hx hk seed law⟩
  have bd : BddBelow S := ⟨-1, fun _ hd => hd.2.lower seed⟩
  obtain ⟨d, hdS, near⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ (exp_pos (-3*G)))
  have hd := hdS.1
  have hg : C ≤ 5*G := by linarith [h.cy]
  rcases hdS.2.split (exp (-3*G) + exp (-(5*G))) law h.ci hg with r | r
  · -- impossible reduction
    exfalso
    have hd' : d ≤ C*(5*(G+1)) := by linarith only [hd,h.ci]
    have better : d - exp (-3*G) ∈ S := by
      refine ⟨(sub_le_self _ (exp_pos _).le).trans hd, r.mono ?_ (by linarith)⟩
      have fee := softFee h hd'
      rw [show -4*G = -G + -3*G by ring, exp_add] at fee
      unfold cost
      linear_combination fee + exp (-3*G)*hp
    linarith only [csInf_le bd better,near]
  · -- good clip
    refine r.mono ?_ ?_
    · unfold cost
      linear_combination p*(hdS.2.lower seed)
    · have : exp (-(5*G)) ≤ exp (-3*G) := exp_le_exp.mpr (by linarith)
      calc
        _ ≤ 3*exp (-3*G) := by linarith
        _ ≤ exp G * exp (-3*G) := by gcongr; linarith [add_one_le_exp G]
        _ = _ := by rw [← exp_add]; congr 1; ring

/-- One ascending hard step. Exponential plus polynomial potential. -/
lemma hardFactor (h : Large C y) :
    2*(C*(2*(y+1))^4) ≤ exp y ∧
    C*(2*(y+1))^4 ≤ 16*((y+1)^6-y^6) := by
  obtain ⟨ci,cy,ten,rate⟩ := h
  have y1 : 1 ≤ y := by linarith
  constructor
  · have hy : 2*(y+1) ≤ y^2 := by nlinarith
    calc
      _ ≤ y*(y*(y^2)^4) := by gcongr; linarith
      _ = y^10 := by ring
      _ ≤ y^20 := by gcongr; decide
      _ ≤ _ := rate
  · have cy' : C ≤ y+1 := by linarith
    have pow : y^5 ≤ (y+1)^5 := by gcongr; linarith
    linear_combination (2*(y+1))^4*cy' + 16*y*pow

def upCost (M X y : ℝ) := X - 2*exp (-y) + 16*y^6*M⁻¹

lemma upStep (h : Large C y) (hm : 1 ≤ M) (law : Hard R M C (fun _ => 0))
    (r : Reach R (upCost M X y) (exp (-2*y))) :
    Reach R (upCost M X (y+1)) (exp (-2*(y+1))) := by
  have hg : C ≤ 2*(y+1) := by linarith [h.cy,h.ten]
  rw [neg_mul]
  apply (r.hard law h.ci hg (exp_pos _).le).mono _ le_rfl
  obtain ⟨factor,dy⟩ := hardFactor h
  have ci := h.ci
  have he : exp (-(2*(y+1))) ≤ exp (-2*y) := exp_le_exp.mpr (by linarith)
  have hid : exp y*exp (-2*y) = exp (-y) := by rw [← exp_add]; congr 1; ring
  unfold upCost
  linear_combination exp (-2*y)*factor + M⁻¹*dy + C*(2*(y+1))^4*he + hid + exp_step y

lemma up (big : ∀ y ≥ G, Large C y) (hm : 1 ≤ M)
    (law : Hard R M C (fun _ => 0)) (r : Reach R X (exp (-2*G))) (g : ℝ) :
    Reach R (X + 2*exp (-G) + 16*g^6*M⁻¹) (exp (-g)) := by
  have hG := (big G le_rfl).ten
  rcases le_total g (2*G) with hg|hg
  · exact r.mono ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*exp (-G))).trans
      (le_add_of_nonneg_right (by positivity))) (exp_le_exp.mpr (by linarith))
  have iterate (n : ℕ) :
      Reach R (upCost M (X+2*exp (-G)) (G+n)) (exp (-2*(G+n))) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero, upCost, add_sub_cancel_right]
      exact r.mono (le_add_of_nonneg_right (by positivity)) le_rfl
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact upStep (big _ (by simp)) hm law ih
  have hy : G + ⌈g/2-G⌉₊ ≤ g := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ g/2-G)]
  refine (iterate ⌈g/2-G⌉₊).mono ?_ (exp_le_exp.mpr (by linarith [Nat.le_ceil (g/2-G)]))
  unfold upCost
  exact add_le_add (sub_le_self _ (by positivity)) (by gcongr)
