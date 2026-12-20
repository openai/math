/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Polygon.Defect
public import OAI.NumberTheory.RankCircuits.Polygon.Barrier

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Polygon


open NSA
open Arena.Pt

variable {g : Scale} {A : Arena g} {V : A.Obj}

private theorem mid_transfer (X Y : V.Pt) (a b c : g.R)
    (ha : 0 ≤ a ∧ a ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (hb : b = (a+c)/2) :
    X.seg Y b = (X.seg Y a).seg (X.seg Y c) (1/2) := by
  flat X Y
  rw [max_eq_left ha.1,min_eq_left ha.2,max_eq_left hc.1,min_eq_left hc.2,
    max_eq_left (by cash : 0 ≤ b), min_eq_left (by cash : b ≤ 1)]
  norm_num
  subst b; ring

def line (X : ℕˢ → V.Pt) (n i : ℕˢ) : V.Pt :=
  (X 0).seg (X n) (idx g n i / g.res n)

section

variable (X : ℕˢ → V.Pt) (hx : Legal X) (n : ℕˢ) (hn : g.Mod n)

theorem line_zero : line X n 0 = X 0 := by simp [line, idx_zero]

include hn

theorem line_legal : Legal (line X n) := by
  suffices ∀ y : ℕˢ → g.R, Legal y → Legal (fun i => (X 0).seg (X n) (y i / g.res n)) from
    this _ (idx_legal hn)
  intro y hy
  legal

theorem line_end : line X n n = X n := by
  by_cases h : n = 0
  · subst n; exact line_zero ..
  have := res_big hn (by standardize with h; omega)
  rw [line, idx_self, div_self (by cash), seg_one]


private theorem box (i : ℕˢ) :
    0 ≤ idx g n i / g.res n ∧ idx g n i / g.res n ≤ 1 := by
  constructor <;> cash [idx_box hn i]

theorem line_edge {i} (hi : i < n) :
    (line X n i).d (line X n (i+1)) = (X 0).d (X n) / g.res n := by
  have a := box n hn i
  have b := box n hn (i+1)
  unfold line
  rw [d_seg_same _ _ a.1 a.2 b.1 b.2, idx_succ hn hi]
  rw [show |idx g n i / g.res n - (idx g n i + 1) / g.res n| = 1 / g.res n by
    cash only [idx_box hn i]]
  ring

theorem line_mid {i} (hi : i+1 < n) :
    line X n (i+1) = (line X n i).seg (line X n (i+1+1)) (1/2) := by
  have hi' : i < n := by standardize with hi; omega
  exact mid_transfer _ _ _ _ _ (box n hn _) (box n hn _) (by
    rw [idx_succ hn hi, idx_succ hn hi']; ring)

variable {ε : g.R} (hε : 0 ≤ ε)
variable (hb : ∀ i, i+1 < n → defect (X i) (X (i+1)) (X (i+1+1)) ≤ ε^2)
include hx hε hb

private theorem deviation_aux {j} (hj : j ≤ n) :
    (X j).d (line X n j) ≤ g.res j * (g.res n - g.res j) * ε := by
  have l : Legal (fun i => (X i).d (line X n i)) := by
    have : Legal (line X n) := line_legal X n hn
    legal
  refine barrier l hn ε (by simp [line_zero]) (by simp [line_end X n hn]) ?_ hj
  intro i hi
  calc
    _ ≤ _ := d_triangle (X (i+1)) ((X i).seg (X (i+1+1)) (1/2)) (line X n (i+1))
    _ ≤ _ := by
      rw [line_mid X n hn hi]
      cash (tier:=0) only [near_mid hε (hb i hi), d_seg_diag
        (X i) (X (i+1+1)) (line X n i) (line X n (i+1+1)) (t:=1/2) (by cash) (by cash)]

theorem deviation {j} (hj : j ≤ n) :
    (X j).d ((X 0).seg (X n) (g.res j / g.res n)) ≤
    g.res j * (g.res n - g.res j) * ε := by
  simpa only [line, idx_eq hj] using deviation_aux X hx n hn hε hb hj

private theorem lower_aux (pos : 0 < n)
    (lo : g.R) (hl : ∀ i < n, lo ≤ ((X i).d (X (i+1)))^2) :
    lo ≤ ((X 0).d (X n) / g.res n)^2 + 6*(g.res n)^2*ε^2 := by
  let U := line X n
  let H := fun i => ((U i).d (X (i+1)))^2 - ((X i).d (X (i+1)))^2 - ((X i).d (U i))^2
  have lU : Legal U := line_legal X n hn
  have lH : Legal H := by unfold H; legal
  have H0 : H 0 = 0 := by unfold H U; simp [line_zero]
  obtain ⟨i,hi,m⟩ := max_exists lH (n:=n-1) (by
    have : (0 : ℝˢ) ≤ ((n-1:ℕˢ):ℝˢ) ∧ ((n-1:ℕˢ):ℝˢ) ≤ n := by standardize; exact_mod_cast And.intro (Nat.zero_le _) (Nat.sub_le n 1)
    trop)
  have lt : i < n := by standardize with pos hi; omega
  have L := hl i lt
  have e : (U i).d (U (i+1)) = _ := line_edge X n hn lt
  rcases lt_or_eq_of_le (by standardize with lt; omega : i+1 ≤ n) with ii | ii
  · have m' := m (i+1) (by standardize with ii; omega)
    have r := against_edge hε (hb i ii) (U i) (U (i+1))
    rw [e] at r
    have r' : lo ≤ ((X 0).d (X n) / g.res n)^2 + 4*ε*(X (i+1)).d (U (i+1)) + 2*ε^2 := by
      cash (tier:=0) only [r, L, m']

    have dev : (X (i+1)).d (U (i+1)) ≤ (g.res n)^2 * ε := by
      refine (deviation_aux X hx n hn hε hb ii.le).trans ?_
      apply mul_le_mul_of_nonneg_right _ hε
      rw [← idx_eq ii.le]
      cash only [idx_box hn (i+1)]
    have pay := mul_le_mul_of_nonneg_left dev hε
    cash only [r', pay, one_le_pow₀ (n:=2) (res_big hn pos)]
  · have endp : U (i+1) = X (i+1) := by rw [ii]; exact line_end X n hn
    rw [endp] at e
    have m' := m 0 (by cash)
    rw [H0] at m'
    unfold H at m'
    rw [e] at m'
    cash only [m', L]

theorem chord_sq_lower
    (lo : g.R) (hl : ∀ i < n, lo ≤ ((X i).d (X (i+1)))^2) :
    (g.res n)^2 * (lo - 6*(g.res n)^2*ε^2) ≤ ((X 0).d (X n))^2 := by
  by_cases z : n = 0
  · rw [z, ← idx_self, idx_zero]; cash
  have pos : 0 < n := by standardize with z; omega
  rw [mul_comm, ← le_div_iff₀ (by cash only [res_big hn pos]), ← div_pow, sub_le_iff_le_add]
  exact lower_aux X hx n hn hε hb pos lo hl

omit hε hb in
theorem chord_sq_upper
    (hi : g.R) (hh : ∀ i < n, ((X i).d (X (i+1)))^2 ≤ hi) :
    ((X 0).d (X n))^2 ≤ (g.res n)^2 * hi := by
  by_cases z : n = 0
  · rw [z, ← idx_self, idx_zero, d_self]; cash
  have pos : 0 < n := by standardize with z; omega
  let d := hi.sqrt
  have dp : 0 ≤ d := hi.sqrt_props.1
  have dq : d^2 = hi := by cash only [hh 0 pos, hi.sqrt_props]
  have v : (X 0).d (X n) ≤ (X 0).d (X 0) + g.res n * d := by
    apply step (f := fun i => (X 0).d (X i)) (by legal) hn
    intro i lt
    cash only [d_triangle (X 0) (X i) (X (i+1)), hh i lt, dp,dq]
  rw [d_self, zero_add] at v
  simpa only [mul_pow, dq] using pow_le_pow_left₀ (d_nonneg ..) v 2

end

end OAI.NumberTheory.RankCircuits.Polygon
