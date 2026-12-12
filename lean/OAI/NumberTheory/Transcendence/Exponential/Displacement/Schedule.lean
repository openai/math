module

public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Code
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Packet
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Scheduling and sizes for displacement boards

Here we configure an integer board (`Probe.Board`) and choose its displacement-model
parameters to meet quantitative requirements. The main `exists_schedule` leaves
extra budget for later amplification parameters. Everything needed in the large-prime
margin is allowed to be polynomial in the asymptotic variable `s`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness

open Matrix MvPolynomial PolyAction Probe Filter

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}

abbrev Island := Option (Fin (2*H.e))
abbrev Lane (i : H.Island) := Fin (i.elim (H.e+1) (fun _ => H.e))
abbrev Key (_H : Witness G x y) (J : ℕ) := Mon (Coord ι ν) J
abbrev Arg (J : ℕ) (i : H.Island) := H.Lane i × H.Key J

structure Schedule where
  s : ℕ
  b : ℕ
  L : ℕ
  stride : ℕ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  J : ℕ
  N : ℕ
  le : L * stride + 2*H.e ≤ N

def mat (J N l : ℕ) (i : H.Island) : Matrix (H.Space J N) (H.Arg J i) ℤ :=
  match i with
  | none => H.matA J N l
  | some _ => H.matB J N l

variable {H}

namespace Schedule

attribute [instance] nz_s nz_b nz_L nz_stride
variable (S : H.Schedule)

def time (i : H.Island) (k : Fin S.L) : ℕ :=
  k.val * S.stride + i.elim 0 (fun a => a.val + 1)

lemma time_le (i : H.Island) (k : Fin S.L) : S.time i k ≤ S.N := by
  apply le_trans _ S.le
  unfold time
  apply Nat.add_le_add (Nat.mul_le_mul_right _ k.isLt.le)
  cases i with
  | none => exact Nat.zero_le _
  | some a => exact a.isLt

lemma time_some (a : Fin (2*H.e)) (k : Fin S.L) :
    S.time (some a) k = (S.time none k + 1) + a.val := by
  simp [time]; omega

@[implicit_reducible]
def board [DecidableEq ν] : Board where
  s := S.s
  b := S.b
  n := 1
  m := 1
  U := 1
  L := S.L
  stride := S.stride
  ib := 2*H.e
  r := 1
  c := 1
  I := H.Arg S.J
  W := H.Space S.J S.N
  M := H.Key S.J
  T i k := H.mat S.J S.N (S.time i k) i
  nz_ib := ⟨(Nat.mul_pos (by decide) H.e_pos).ne'⟩
  neI i := by
    have hl : 0 < i.elim (H.e+1) (fun _ => H.e) := by
      cases i
      · exact Nat.zero_lt_succ _
      · exact H.e_pos
    exact ⟨⟨⟨0,hl⟩,0⟩⟩

end Schedule

/-! ### Entry size -/

variable (H)

section Height

open scoped MvPolynomialNorm

private lemma column_bound {B : ℝ} (hb : 0 ≤ B)
    (hd : ‖H.d‖ ≤ B)
    (hc : ∀ i, ∑ j, ‖H.c i j‖ ≤ B)
    (hs : ∀ i j, ‖H.seed i j‖ ≤ B)
    {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : H.Key J) (p : H.Track J N) :
    ‖H.column N l i m p‖ ≤ B ^ (N+1) := by
  have hrun (k : ℕ) (r : Fin H.e) :
      ‖((H.c ^ k) *ᵥ H.seed i) r‖ ≤ B ^ (k+1) := by
    induction k generalizing r with
    | zero => simpa using hs i r
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ' B]
      apply le_trans _ (mul_le_mul_of_nonneg_right (hc r) (by positivity))
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)))
  rw [column, coeffVec_apply, runP]
  refine (MvPolynomial.norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
  rw [norm_monomial, norm_one, one_mul, show N+1 = (N-l)+(l+1) by omega, pow_add]
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hd _))
    (hrun _ _) (norm_nonneg _) (by positivity))

private lemma mat_bound_of_column {B : ℝ} (hb : 0 ≤ B) (l : ℕ)
    (h : ∀ i (m : H.Key J) p, ‖H.column N l i m p‖ ≤ B)
    (i : H.Island) (w : H.Space J N) (j : H.Arg J i) :
    ‖H.mat J N l i w j‖ ≤ ((l:ℝ)+1) * B := by
  have h0 : ‖(0:ℤ)‖ ≤ ((l:ℝ)+1) * B := by rw [norm_zero]; positivity
  have hle : B ≤ ((l:ℝ)+1) * B := le_mul_of_one_le_left hb (by simp)
  cases i with
  | none =>
    change ‖H.matA J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact (h _ _ _).trans hle
    · change ‖(if r.val < j.1.val then H.column N l (H.diff j.1 r) j.2 else 0) p‖ ≤ _
      split
      · exact (h _ _ _).trans hle
      · exact h0
    · exact h0
  | some a =>
    change ‖H.matB J N l w j‖ ≤ _
    rcases w with ⟨(_|r|r),p⟩
    · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ)
        a' ((-(l : ℤ)) • H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Int.norm_natCast]
        exact mul_le_mul (by simp) (h _ _ _) (norm_nonneg _) (by positivity)
      · exact h0
    · let a' : Fin H.e := j.1
      change ‖Pi.single (M := fun _ : Fin H.e => H.Track J N → ℤ) a' (H.column N l 0 j.2) r p‖ ≤ _
      erw [Pi.single_apply]
      split
      · exact (h _ _ _).trans hle
      · exact h0

lemma exists_mat_bound :
    ∃ A : ℕ, ∀ J N l, l ≤ N → ∀ i w j,
      |(H.mat J N l i w j : ℝ)| ≤ Real.exp (↑((N+1)*A) : ℝ) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖H.c i j‖)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun ij : Fin (H.e+1) × Fin H.e => ‖H.seed ij.1 ij.2‖)).bddAbove
  obtain ⟨a,ha⟩ := exists_nat_ge (max ‖H.d‖ (max c s))
  have hb := ha.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  use 1+a
  intro J N l hl i w j
  rw [← Int.norm_eq_abs]
  refine (H.mat_bound_of_column (by positivity) l
    (H.column_bound (Real.exp_pos a).le ((le_max_left ..).trans hb)
      (fun i => (hc ⟨i,rfl⟩).trans ((le_max_of_le_right (le_max_left ..)).trans hb))
      (fun i j => (hs ⟨(i,j),rfl⟩).trans ((le_max_of_le_right (le_max_right ..)).trans hb))
      hl) i w j).trans ?_
  · rw [mul_add, mul_one, Nat.cast_add, Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.add_one_le_exp l).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ_of_le hl))

end Height

/-! ### Small relative dimension increment -/

private lemma choose_diff (n k b : ℕ) :
    (n+1) * ((n+b).choose k - n.choose k) ≤ (n+b).choose k * k * b := by
  cases k with
  | zero => simp
  | succ k =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, mul_add _ b 1, mul_one, add_comm (_ * b)]
      have h : (n+b+1).choose (k+1) - n.choose (k+1) =
          (n+b).choose k + ((n+b).choose (k+1) - n.choose (k+1)) := by
        rw [Nat.choose_succ_succ, Nat.add_sub_assoc]
        exact Nat.choose_le_choose _ (Nat.le_add_right ..)
      rw [h, mul_add]
      apply Nat.add_le_add
      · rw [← Nat.add_one_mul_choose_eq]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.choose_le_choose _ (Nat.le_succ _))))

private lemma choose_gap {n k b c : ℕ} (h : k * b * (c+1) ≤ n+1) :
    ((n+b).choose k - n.choose k) * c ≤ n.choose k := by
  have h1 : ((n+b).choose k - n.choose k) * (c+1) ≤ (n+b).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (choose_diff n k b)).trans ?_
    rw [mul_assoc _ k b, mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans_eq (mul_comm ..)
  rw [mul_add, mul_one] at h1
  omega

/-! ### Asymptotic budget -/

def Grows (f : ℕ → ℕ) : Prop := ∃ A : ℕ, ∀ᶠ s in atTop, f s ≤ s^A

namespace Grows

lemma const (c : ℕ) : Grows (fun _ => c) :=
  ⟨1, (eventually_ge_atTop c).mono (by simp)⟩

lemma base : Grows (fun s => s) := ⟨1, by simp⟩

variable {f g : ℕ → ℕ}

lemma mono (hf : Grows f) (h : ∀ s, g s ≤ f s) : Grows g :=
  let ⟨A,hf⟩ := hf
  ⟨A,hf.mono fun s => le_trans (h s)⟩

lemma max' (hf : Grows f) (hg : Grows g) : Grows (fun s => max (f s) (g s)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use max a b
  filter_upwards [ha,hb,eventually_ge_atTop 1] with s hs ht hp
  exact max_le (hs.trans (Nat.pow_le_pow_right hp (le_max_left ..)))
    (ht.trans (Nat.pow_le_pow_right hp (le_max_right ..)))

lemma mul (hf : Grows f) (hg : Grows g) : Grows (fun s => f s * g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use a+b
  filter_upwards [ha,hb] with s hs ht
  rw [pow_add]
  exact Nat.mul_le_mul hs ht

lemma add (hf : Grows f) (hg : Grows g) : Grows (fun s => f s + g s) :=
  ((const 2).mul (hf.max' hg)).mono (by intro s; omega)

lemma pow (hf : Grows f) (k : ℕ) : Grows (fun s => f s ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma cardMon (hf : Grows f) (σ : Type) [Fintype σ] :
    Grows (fun s => Fintype.card (Mon σ (f s))) :=
  ((hf.add (const 1)).pow (Fintype.card σ)).mono fun _ => Mon.card_le ..

end Grows

private lemma pow_lt_exp (C : ℕ) : ∀ᶠ s : ℕ in atTop, ((s ^ C : ℕ) : ℝ) < Real.exp s := by
  have h := (Real.tendsto_exp_div_pow_atTop C).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with s hs hp
  rw [Function.comp_apply, lt_div_iff₀ (by positivity), one_mul] at hs
  rwa [Nat.cast_pow]

/-! ### Preparation of model -/

variable [DecidableEq ν]

abbrev dim (_H : Witness G x y) (J : ℕ) := Fintype.card (Mon (Coord ι ν) J)

private lemma boardModel (S : H.Schedule) (C : ℕ)
    (he : H.e ≤ C)
    (hL : S.L = S.board.s ^ 100000000) (hl : S.L ≤ S.b)
    (hs : 10^1000 ≤ S.stride) (hs' : S.stride ≤ S.b) (hb : S.b ≤ S.s ^ C)
    (hg : Fintype.card (Coord ι ν) * ((S.N+1)*H.dBase) * (S.s^100 + 1) ≤ S.J)
    (hw : (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) ≤ S.b)
    (ht : ∀ l ≤ S.N, ∀ i w j, |(H.mat S.J S.N l i w j : ℝ)| ≤ Real.exp S.b) :
    S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) := by
  have hc : Nat.card S.board.W = (2*H.e^2+H.e) * H.dim (H.deg S.J S.N) := by
    change Nat.card (H.Space S.J S.N) = _
    simp [Space, Track, Nat.card_eq_fintype_card, dim]
    ring
  refine {
    e_pos := H.e_pos
    e_le := he
    d_le := ?_
    d_gap := ?_
    b_low := hL.ge.trans hl
    b_high := hb
    L_eq := hL
    stride_low := hs
    stride_high := hs'
    ib_eq := rfl
    card_M := Nat.card_eq_fintype_card
    card_W := hc
    card_A := ?_
    card_B := ?_
    width := hc.le.trans hw
    T_le := fun i k => ht _ (S.time_le i k) i
  }
  · unfold dim deg
    rw [Mon.card, Mon.card]
    exact Nat.choose_le_choose _ (by omega)
  · unfold dim deg
    rw [Mon.card, Mon.card, add_right_comm S.J]
    exact choose_gap (hg.trans (by omega))
  · change Nat.card (H.ArgA _) = _
    simp [ArgA, Nat.card_eq_fintype_card, dim]
  · intro i
    change Nat.card (H.ArgB _) = _
    simp [ArgB, Nat.card_eq_fintype_card, dim]

private lemma exists_schedule_aux (stride : ℕ) (hp : 0 < stride) (hs : 10^1000 ≤ stride)
    (L : ℕ → ℕ) (hl : Grows L) (hLp : ∀ s, 0 < s → 0 < L s)
    (hL : ∀ s, L s = s ^ 100000000)
    (D : ℕ) (r : ℕ → ℕ) (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s := by
  obtain ⟨A,ha⟩ := H.exists_mat_bound
  let N s := L s * stride + 2*H.e
  let delta s := (N s + 1) * H.dBase
  let J s := Fintype.card (Coord ι ν) * delta s * (s ^ 100 + 1)
  let width s := (2*H.e^2+H.e) * H.dim (H.deg (J s) (N s))
  have hn : Grows N := (hl.mul (.const _)).add (.const _)
  have hd : Grows delta := (hn.add (.const _)).mul (.const _)
  have hj : Grows J :=
    ((Grows.const _).mul hd).mul ((Grows.base.pow _).add (.const _))
  have hw : Grows width :=
    (Grows.const _).mul ((hj.add hd).cardMon (Coord ι ν))
  obtain ⟨a,hbudget⟩ :=
    (hl.max' (.const stride)).max' (((hn.add (.const 1)).mul (.const A)).max'
      (hw.max' (hr J hj)))
  let C := max a (max D H.e)
  refine ⟨C, le_max_of_le_right (le_max_left ..), ?_⟩
  filter_upwards [hbudget, eventually_gt_atTop 0, pow_lt_exp a] with s hbud sp hbin
  simp only [max_le_iff] at hbud
  obtain ⟨⟨hbl,hbs⟩,hbA,hbw,hbr⟩ := hbud
  let S : H.Schedule := {
    s := s
    b := s^a
    L := L s
    stride := stride
    nz_s := ⟨sp.ne'⟩
    nz_b := ⟨(pow_pos sp a).ne'⟩
    nz_L := ⟨(hLp _ sp).ne'⟩
    nz_stride := ⟨hp.ne'⟩
    J := J s
    N := N s
    le := le_rfl
  }
  refine ⟨S,rfl,?_,hbr,hbin⟩
  apply H.boardModel S C (le_max_of_le_right (le_max_right ..)) (hL S.board.s) hbl hs hbs
    (Nat.pow_le_pow_right sp (le_max_left ..)) le_rfl hbw
  intro l hl i w j
  exact (ha _ _ _ hl i w j).trans
    (Real.exp_le_exp.mpr (Nat.cast_le.mpr hbA))

/-- Fix any lower bound `D` for the controlling constant and an extra budget requirement
`r` polynomial in `J`. Then for all large `s` we can exhibit parameters making a model. -/
lemma exists_schedule (D : ℕ) (r : ℕ → ℕ)
    (hr : ∀ f, Grows f → Grows (fun s => r (f s))) :
    ∃ C, D ≤ C ∧ ∀ᶠ s in atTop, ∃ S : H.Schedule,
      S.board.s = s ∧ S.board.Model C H.e (H.dim S.J) (H.dim (H.deg S.J S.N)) ∧
      r S.J ≤ S.b ∧ (S.b:ℝ) < Real.exp s :=
  H.exists_schedule_aux (10^1000) (pow_pos (by decide) _) le_rfl
    (fun s => s ^ 100000000) (Grows.base.pow _) (fun _ hs => pow_pos hs _) (fun _ => rfl)
    D r hr

end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
