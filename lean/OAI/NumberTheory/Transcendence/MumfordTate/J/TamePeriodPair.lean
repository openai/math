module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameInterpolation
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameMinors
import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# A pair of period matrices gives the digit estimate

Applies the minors lemma to the specialization of periods with a
choice of sufficiently positive twist.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Matrix Groups Arith.Local Arith.Local.Cut

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Sufficient jet length for twist `N` and dimension `r`. -/
def precision (N r : ℕ) : ℕ := 8 + 4 * N * (r + 1)

theorem precision_mono {N N' r r'} (h : N ≤ N') (h' : r ≤ r') :
    precision N r ≤ precision N' r' := by unfold precision; gcongr

theorem eight_le_precision (N r) : 8 ≤ precision N r := Nat.le_add_right _ _

theorem two_mul_le_precision (N r) : 2 * N ≤ precision N r := by
  refine le_trans ?_ (precision_mono (le_refl N) (Nat.zero_le r))
  unfold precision
  omega

structure SpecialFrame (p L : ℕ) [Fact p.Prime] where
  good : Good p L
  back : res (Qpbar p) →+* res (Qpbar p)
  back_pow : ∀ x, back x ^ p = x
  t : Cut p L
  χ : inertia p → (res (Qpbar p))ˣ
  prime_field : ∀ g, χ g ^ p = χ g
  t_val : t.val = 1 / (p - 1 : ℝ)
  act_t : ∀ g : inertia p, act g t = good.coeff (χ g).val * t

variable {p m L : ℕ} [hp : Fact p.Prime]
local notation "k" => res (Qpbar p)
local notation "I" => inertia p

noncomputable def SpecialFrame.twist (s : SpecialFrame p L) (N : ℕ) (V : I → GL n k) (g : I) :
    Matrix n n k :=
  (s.χ g).val ^ N • (V g).val.map s.back

/-- Specialized periods after twist. -/
structure PeriodPair (s : SpecialFrame p L) (N : ℕ) (V : I → GL n k) (w : n → ℤ)
    (Y Y' : Matrix n n (Cut p L)) : Prop where
  bound : ∀ j, |w j| ≤ N
  room : precision N (Fintype.card n) ≤ L
  col : ∀ i j, ((N : ℝ) + w j) / p ≤ (Y i j).val
  row : ∀ i j, ((N : ℝ) - w j) / p ≤ (Y' j i).val
  dual : Y * Y' = s.t ^ (2 * N) • 1
  eqv : ∀ g : I, Y.map (act g) = (s.twist N V g).map s.good.coeff * Y

def HasPair (L : ℕ) (V : I → GL n k) (w : n → ℤ) : Prop :=
  ∃ s : SpecialFrame p L, ∃ N Y Y', PeriodPair s N V w Y Y'

variable {s : SpecialFrame p L} {N : ℕ}
variable {V : inertia p → GL n (res (Qpbar p))} {w : n → ℤ}

private theorem twist_pow_one {g : I} (hv : V g ^ m = 1) (hχ : s.χ g ^ m = 1) :
    s.twist N V g ^ m = 1 := by
  rw [SpecialFrame.twist, smul_pow, pow_right_comm, ← Units.val_pow_eq_pow_val, hχ,
    Units.val_one, one_pow, one_smul, ← Matrix.map_pow, ← Units.val_pow_eq_pow_val, hv]
  exact Matrix.map_one _ s.back.map_zero s.back.map_one

namespace PeriodPair

variable {Y Y' : Matrix n n (Cut p L)} (h : PeriodPair s N V w Y Y')
include h

private theorem gap :
    2 * (N : ℝ) * Fintype.card n / (p - 1) < ((L : ℝ) - 4) / p := by
  have h2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hl : 4 * (N : ℝ) * Fintype.card n < L - 4 := by
    have : (8 : ℝ) + 4 * N * (Fintype.card n + 1) ≤ L := by exact_mod_cast h.room
    linarith
  rw [div_lt_div_iff₀ (by linarith) (p_pos p)]
  calc
    _ ≤ 2 * (N : ℝ) * Fintype.card n * (2 * (p - 1 : ℝ)) := by gcongr; linarith
    _ = 4 * (N : ℝ) * Fintype.card n * (p - 1 : ℝ) := by ring
    _ < _ := mul_lt_mul_of_pos_right hl (by linarith)

private theorem det_eq :
    Y.det.val + Y'.det.val = 2 * (N : ℝ) * Fintype.card n / (p - 1) := by
  have lt := h.gap.trans
    (div_lt_div_of_pos_right (sub_lt_self (L : ℝ) (by norm_num)) (p_pos p))
  have e := val_mul Y.det Y'.det
  rw [← det_mul, h.dual, det_smul_of_tower, det_one, smul_eq_mul, mul_one, ← pow_mul,
      val_pow, s.t_val, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one_div,
      min_eq_left lt.le] at e
  exact min_eq_iff.mp e.symm |>.resolve_right (fun z => lt.ne' z.1) |>.1

private theorem det_le :
    Y.det.val ≤ (∑ j, ((N : ℝ) + w j) / p) +
      2 * (N : ℝ) * Fintype.card n / (p - 1) / p := by
  have row := Minors.val_det_ge (Y := Y'.transpose) h.row
  rw [det_transpose] at row
  have lt : Y'.det.val < L / (p : ℝ) :=
    (le_add_of_nonneg_left (val_nonneg Y.det)).trans_lt
      ((h.det_eq.trans_lt h.gap).trans
        (div_lt_div_of_pos_right (sub_lt_self _ (by norm_num)) (p_pos p)))
  have bound := (min_le_iff.mp row).resolve_right lt.not_ge
  apply le_of_add_le_add_right (a := Y'.det.val)
  rw [h.det_eq]
  refine le_trans ?_ (add_le_add le_rfl bound)
  rw [add_right_comm, ← Finset.sum_add_distrib]
  simp only [← add_div, add_add_sub_cancel, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hp0 := p_pos p
  have hp1 := sub_pos.mpr (one_lt_p p)
  apply le_of_eq
  field_simp
  ring

private theorem assigned (hm : m ≠ 0) (hχ : ∀ g, s.χ g ^ m = 1)
    (power : ∀ g, ∃ a : ℕ, (V g ^ m) ^ (p ^ a) = 1) :
    Minors.Assigned m (2 * (N : ℝ) * Fintype.card n / (p - 1) / p)
      (fun j => ((N : ℝ) + w j) / p) (s.twist N V) :=
  Minors.Sharp.assigned (Y := Y) (s := s.good)
    ⟨hm, h.col, h.det_le, (le_add_of_nonneg_right (val_nonneg Y'.det)).trans_lt
      (h.det_eq.trans_lt h.gap), h.eqv, fun g => by
        obtain ⟨a, ha⟩ := power g
        exact ⟨a, by
          rw [← pow_mul]
          exact twist_pow_one (by rwa [pow_mul]) (by rw [pow_mul, hχ, one_pow])⟩⟩

private theorem cyclo (hm : m ≠ 0) (hχ : ∀ g, s.χ g ^ m = 1) :
    ∃ c : ℤ, (c : ℝ) / m = 1 / (p - 1 : ℝ) ∧ ∀ g, s.χ g = fundamental p m g ^ c := by
  have margin : s.t.val < ((L : ℝ) - 4) / p := by
    have h2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    have hl : 8 ≤ (L : ℝ) := by
      exact_mod_cast (eight_le_precision _ _).trans h.room
    rw [s.t_val, div_lt_div_iff₀ (by linarith) (p_pos p)]
    nlinarith only [h2, hl]

  obtain ⟨c, hc, e⟩ := s.good.eigen margin hm
    (χ := fun g => (s.χ g).val) (fun g => by rw [← Units.val_pow_eq_pow_val, hχ]; rfl) s.act_t
  exact ⟨c, by rw [hc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm), s.t_val], fun g =>
    Units.ext (e g)⟩

end PeriodPair

private theorem within_of_carry {a w : ℤ} (hw : |w| ≤ L)
    (hc : Within p m L ((p : ℤ) * a - m * w)) :
    Within p m L a := by
  have p1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  unfold Within at *
  rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at *
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < p by omega)
  rw [mul_left_comm, ← abs_of_nonneg (show (0 : ℤ) ≤ p by omega), ← abs_mul]

  rw [abs_of_nonneg (show (0 : ℤ) ≤ p by omega), ← sub_add_cancel ((p : ℤ) * a) ((m : ℤ) * w)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by omega)).trans ?_
  rw [mul_add, abs_mul _ w, Int.abs_natCast]
  calc
    _ ≤ (L : ℤ) * m + (p - 1 : ℤ) * ((m : ℤ) * L) := add_le_add hc (by gcongr)
    _ = _ := by ring

private theorem carry_bound {b w c : ℤ} {d : ℕ}
    (hm : m ≠ 0)
    (hb : |(b : ℝ) / m - ((N : ℝ) + w) / p| ≤ 2 * (N : ℝ) * d / (p - 1) / p)
    (hc : (c : ℝ) / m = 1 / (p - 1 : ℝ))
    (room : precision N d ≤ L) :
    Within p m L ((p : ℤ) * (b - N * c) - m * w) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hp0 := p_pos p
  have hp1 := sub_pos.mpr (one_lt_p p)
  have e : ((p : ℝ) * ((b : ℝ) - N * c) - m * w) / m =
      ((b : ℝ) / m - ((N : ℝ) + w) / p) * p - N / (p - 1 : ℝ) := by
    rw [sub_div, mul_div_assoc, sub_div, mul_div_assoc, hc, mul_div_cancel_left₀ _ hm0.ne']
    field_simp
    ring

  rw [Within, Nat.cast_sub hp.out.one_lt.le, ← Int.cast_le (R := ℝ)]
  push_cast
  rw [← div_le_iff₀ hm0, mul_div_assoc, ← abs_of_pos hm0, ← abs_div, abs_of_pos hm0, e,
      mul_comm, ← le_div_iff₀ hp1]
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (show (0 : ℝ) ≤ N / (p - 1 : ℝ) by positivity), abs_mul, abs_of_pos hp0]
  refine (add_le_add ((le_div_iff₀ hp0).mp hb) le_rfl).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hp1.le
  have : (8 : ℝ) + 4 * N * (d + 1) ≤ L := by exact_mod_cast room
  linarith [show (0 : ℝ) ≤ (N : ℝ) * d by positivity]

private theorem untwist (g : I) (B : GL n k) (x y : n → kˣ)
    (h : s.twist N V g = (torus B x).val) (e : ∀ j, x j = s.χ g ^ N * y j) :
    V g = torus (GeneralLinearGroup.map (frobenius k p) B) (fun j => y j ^ p) := by
  have diag : (diagonalGL x).val = (s.χ g).val ^ N • (diagonalGL y).val := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagonalGL_val, e]
    · simp [diagonalGL_val, hij]
  rw [SpecialFrame.twist, torus_apply, Units.val_mul, Units.val_mul, diag, mul_smul_comm,
      smul_mul_assoc] at h
  have pre : GeneralLinearGroup.map s.back (V g) = torus B y :=
    Units.ext (smul_right_injective _ (pow_ne_zero N (s.χ g).ne_zero) h)
  have post := congrArg (GeneralLinearGroup.map (frobenius k p)) pre
  rw [map_torus] at post

  refine Eq.trans ?_ (post.trans (congrArg _ (funext (fun j =>
    Units.ext (Units.val_pow_eq_pow_val _ _).symm))))
  exact Units.ext (Matrix.ext (fun i j => (s.back_pow _).symm))

private theorem PeriodPair.diagonal {Y Y'} (h : PeriodPair s N V w Y Y')
    (hm : ¬ p ∣ m) (hχ : ∀ g, s.χ g ^ m = 1)
    (power : ∀ g, ∃ a : ℕ, (V g ^ m) ^ (p ^ a) = 1) (g) (hg : V g ^ m = 1) :
    Matches p m (fundamental p m g) L (V g) w := by
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero _)
  obtain ⟨b, hb, poly⟩ := h.assigned hm0 hχ power
  obtain ⟨c, hc, cyclo⟩ := h.cyclo hm0 hχ
  let z := fundamental p m g
  let y := fun j => z ^ (b j - N * c)
  have e (j) : z ^ b j = s.χ g ^ N * y j := by
    unfold y z
    rw [cyclo, ← zpow_natCast _ N, ← zpow_mul, mul_comm c, ← zpow_add, add_sub_cancel]
  have ss : IsSS (s.twist N V g) :=
    IsSS.of_pow ((CharP.cast_eq_zero_iff k p m).not.mpr hm)
      (twist_pow_one hg (hχ g))
  obtain ⟨B, hB⟩ := ss.exists_diagonal_of_charpoly (poly g)
  refine ⟨_, _, untwist g B (fun j => z ^ b j) y hB e, fun j => ?_⟩

  have bound := carry_bound hm0 (hb j) hc h.room
  have size : |w j| ≤ L := (h.bound j).trans (by
    have := (two_mul_le_precision _ _).trans h.room
    omega)
  refine ⟨_, _, within_of_carry size bound, bound, rfl, ?_⟩
  rw [zpow_sub, zpow_mul _ (m : ℤ), zpow_natCast, fundamental_pow, one_zpow,
      mul_comm (p : ℤ), zpow_mul, zpow_natCast]
  simp [y, z]

theorem HasPair.digits (h : HasPair L V w)
    (hm : ¬ p ∣ m) {b : ℕ} (hb : p ^ b = m + 1)
    (power : ∀ g, ∃ a : ℕ, (V g ^ m) ^ (p ^ a) = 1) (g) (hg : V g ^ m = 1) :
    Matches p m (fundamental p m g) L (V g) w := by
  obtain ⟨s, N, Y, Y', pair⟩ := h
  refine pair.diagonal hm (fun g => ?_) power g hg
  apply mul_right_cancel (b := s.χ g)
  rw [← pow_succ, ← hb, one_mul]
  clear hb
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, pow_mul, ih, s.prime_field]

theorem Matches.eq_one {T : GL n k} (h : Matches p m 1 L T w) : T = 1 := by
  obtain ⟨B, x, rfl, hx⟩ := h
  have : x = 1 := funext fun j => by
    obtain ⟨_, _, _, _, _, e⟩ := hx j
    exact e.trans (one_zpow _)
  rw [this, map_one]

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
