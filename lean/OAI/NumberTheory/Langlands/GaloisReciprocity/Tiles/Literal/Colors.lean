module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Plate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.GhostOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps

/-!
# Sparse color calibrations

Internal palette choices. Though calibration uses n-bit straightening
on either tier, the palette size is polynomial in a radix r which can
be quite small on a logarithmic scale (still beating base). There is
no loss proportional to the depth times the width of the macro band.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse Real

section Radix

lemma exp_round (d : ℕ) {x : ℝ} (h : 2*(d+1) ≤ x) :
    let y := exp (x/(2*(d+1)))
    (d+1)*log (⌈y⌉₊) ≤ x := by
  intro y
  have one : 1 ≤ y := one_le_exp_iff.mpr (by
    have : 0 ≤ x := (by positivity : (0:ℝ) ≤ 2*(d+1)).trans h
    positivity)
  have : log (⌈y⌉₊) ≤ log 2 + x/(2*(d+1)) := by
    rw [← log_exp (x/_), ← log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ y)]
  have e : log 2 ≤ x/(2*(d+1)) := ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num : _ ≤ (1:ℝ))).trans
    ((one_le_div (by positivity)).mpr h)
  have m : log (⌈y⌉₊) ≤ x/(d+1) := by
    apply this.trans
    rw [div_mul_eq_div_div_swap]
    rw [div_mul_eq_div_div_swap] at e
    linarith
  exact (le_div_iff₀' (by positivity)).mp m


variable [Scope] [Clock]

structure Radix (d : ℕ) (z : ∀ [Tick], ℝ) (r : ∀ [Tick], ℕ) : Prop where
  pos : ∀ [Tick], 0 < r
  fits : Often (log r ≤ z)
  logs : Moderate base (glim (log r))
  inv : Negligible base (glim ((r:ℝ)⁻¹))
  card : Negligible base ((glim (fun [Tick] => (r:ℝ)))^d / rate)

lemma radix_budget {z : ∀ [Tick], ℝ} (hz : Huge (glim z)) (gap : base.log ≺ₙ glim z) :
    ∃ x : ∀ [Tick], ℝ,
      Huge (glim x) ∧ Moderate base (glim x) ∧
      Often (x ≤ z) ∧ glim (exp x) ≤ rate ∧
      ∀ n : ℕ, n * base.log < glim x := by
  have b : Huge base.log := by
    rw [huge_iff]
    intro n; pulse [(limited_std (exp n)).lt large] with h
    rw [← log_exp (n:ℝ)]
    exact Real.log_lt_log (by positivity) h
  let h := min (base^2) (min (glim z) rate.log)
  have le (n : ℕ) : n * base.log < h := by
    refine lt_min ?_ (lt_min ?_ ?_)
    · pulse [huge_iff.mp large n, large.pos] with hn p
      nlinarith [log_le_sub_one_of_pos p]
    · simpa [abs_of_pos b.pos, abs_of_pos hz.pos] using ltO_iff.mp gap n
    · pulse [(between n).lt rich.pos.le, large.pos] with h g
      rw [← log_pow]
      exact log_lt_log (pow_pos g _) h
  have pos : Huge h := b.mono (by simpa using (le 1).le)
  refine ⟨grep h,?_⟩
  rw [glim_grep]
  refine ⟨pos, (moderate_self.pow _).of_le pos.pos.le (min_le_left ..), ?_, ?_, le⟩
  · have : glim (grep h) ≤ glim z := by
      rw [glim_grep]; exact (min_le_right ..).trans (min_le_left ..)
    pulse [this]; exact id
  · have : glim (grep h) ≤ rate.log := by
      rw [glim_grep]; exact (min_le_right ..).trans (min_le_right ..)
    pulse [this,rich.pos] with e p
    exact (exp_le_exp.mpr e).trans_eq (exp_log p)

lemma radix (d : ℕ) {z : ∀ [Tick], ℝ} (hz : Huge (glim z)) (gap : base.log ≺ₙ glim z) :
    ∃ r : ∀ [Tick], ℕ, Radix d z r := by
  obtain ⟨x,hu,m,xz,hx,fit⟩ := radix_budget hz gap
  let r : ∀ [Tick], ℕ := ⌈exp (x/(2*(d+1)))⌉₊
  have p : ∀ [Tick], 0 < r := by intro; unfold r; positivity
  have nn : ∀ [Tick], 0 ≤ log r := by intro; exact log_nonneg (by exact_mod_cast p)
  have h : Often ((d+1) * log r ≤ x) := by
    pulse [(limited_std (2*(d+1))).lt hu] with t
    exact exp_round _ t.le
  have lx : Often (log r ≤ x) := by
    pulse [h] with h
    exact (le_mul_of_one_le_left nn (by simp : (1:ℝ) ≤ d+1)).trans h
  let R := glim (fun [Tick] => (r:ℝ))
  have rp : 0 < R := by unfold R; pulse; exact_mod_cast p
  have gt (n : ℕ) : base^n < R := by
    unfold R
    pulse [fit (2*(d+1)*n), large.pos] with g b
    refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    push_cast at g
    rw [← Real.log_lt_log_iff (pow_pos b _) (exp_pos _), Real.log_pow, log_exp,
      lt_div_iff₀' (by positivity), ← mul_assoc]
    exact g
  have wide : PowerGap base R := by
    intro n; rw [ltO_iff]
    rw [abs_of_pos (pow_pos large.pos _), abs_of_pos rp]
    intro k
    apply lt_trans _ (gt (n+1))
    rw [pow_succ']
    gcongr
    · exact pow_pos large.pos _
    · exact huge_iff.mp large k
  have small := (negligible_inv rp.ne').mpr wide.not_moderate
  have pay : R ^ (d+1) ≤ rate := by
    refine le_trans ?_ hx
    unfold R
    pulse [h] with i
    rw [← Real.log_le_log_iff (pow_pos (by exact_mod_cast p) _) (exp_pos _),
      Real.log_pow, log_exp,Nat.cast_add,Nat.cast_one]
    exact i
  refine ⟨r,p,?_,m.of_le (by pulse; exact nn) (by pulse [lx];exact id),?_,?_⟩
  · pulse [lx,xz] with a b; exact a.trans b
  · rwa [glim_inv]
  · apply small.mono (leO_of_le (div_nonneg (pow_pos rp _).le rich.pos.le) _)
    rwa [← one_div, div_le_div_iff₀ rich.pos rp, ← pow_succ, one_mul]

lemma Radix.sqrt {d : ℕ} {z : ∀ [Tick], ℝ} {r : ∀ [Tick], ℕ} (h : Radix d z r) :
    Negligible base (glim ((√(r:ℝ))⁻¹)) := by
  apply negligible_of_sq
  convert h.inv using 1
  pulse
  rw [inv_pow,sq_sqrt (by positivity)]

end Radix


variable [Scope] [Clock] {M : Mission} {d : ℕ} {k C D P₀ : ℝ} {l : ℕ}
  {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {S : ∀ [Tick], Sheet M} {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ}
  {V A : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup S V A}
  {b : ∀ [Tick], Band} {z : ∀ [Tick], ℝ} {η : HR}

section

lemma mod_bits (e : Paper k L P B prec S) (g : Tune prec a) {m : ∀ [Tick], ℕ}
    (le : ∀ [Tick], m ≤ S.c + S.f) :
    Moderate base (glim (a.amp^2 * m)) := by
  refine (g.size.mul (limited_std (log 2)⁻¹).moderate).of_le (by pulse; positivity) ?_
  pulse [e.valid] with v
  rw [mul_assoc]
  gcongr
  apply le_trans (Nat.cast_le.mpr le)
  rw [← div_eq_mul_inv, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),
    ← scale_bits, scale, ← S.cast_n]
  exact v.fine.2

end

def degree (M : Mission) := (M.r+1)*(M.r+1)*2

abbrev roster [Tick] (b : Band) : Roster where
  groups := Groups
  m := b.m
  band := b.cell


lemma cal_aux (e : Paper k L P B prec S) (hb : Window b) (hz : Huge (glim z))
    (hc : 0 ≤ C) (ck : 2*C ≤ k)
    (hη : fee k a (M.load d b + z) ≤ η)
    {r m : ∀ [Tick], ℕ} (h : Radix (degree M) z r)
    (hm : Moderate base (glim (a.amp^2 * m)))
    {s : Side} {T : ∀ [Tick], Texture L.toMill a.D s (Axis M)}
    (size : ∀ [Tick], T.Size)
    (pal : ∀ [Tick], ∃ p, Specs a T p P₀ C (D + d * |b.t|) l m r b) :
    Texture.Calibrated T (roster b) η := by
  choose p hp using @pal
  refine ⟨by pulse; exact size,p,?_,?_,?_,?_⟩
  · pulse [(limited_std P₀).lt e.huge, e.world.valid, hb.good] with bound v g
    intro i
    exact hp.works bound.le v g (g.cell i) (g.within i)
  · apply le_trans _ hη
    unfold fee
    refine ink_le_of_err (ε := C * (a.amp^2 * m * ((√(r:ℝ))⁻¹))) ?_ ?_
    case refine_2 =>
      rw [glim_mul,glim_mul]
      exact (limited_std C).moderate.mul_negligible (hm.mul_negligible h.sqrt)
    pulse [hz.pos,(limited_std D).lt hz,h.fits] with zpos dz fits
    have ht : 0 ≤ (d:ℝ) * |b.t| := by positivity
    have nn : 0 ≤ M.constant d := zero_le_one.trans ((M.one_le_offset d).trans (M.offset_le d))
    have bm : C * (D + d * |b.t| + log r) ≤ k * (M.load d b + z) := by
      unfold Mission.load
      apply le_trans _ (mul_le_mul_of_nonneg_right ck (by positivity))
      rw [mul_comm 2 C,mul_assoc]
      gcongr
      linarith
    rw [hp.cost,show a.D.amp = a.amp from rfl, div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left bm (sq_nonneg a.amp)]
  · have g := hm.mul (((limited_std ((M.r:ℝ)+1)).moderate).mul h.logs)
    convert g using 1
    pulse
    rw [Drum.level,hp.rear,mul_assoc]
    rfl
  · have g := (limited_std ((l:ℝ)^(degree M))).moderate.mul_negligible h.card
    convert g using 1
    pulse
    rw [hp.colors]
    simp [degree,pow_mul,mul_pow,mul_div_assoc]

public lemma calibrated (e : Paper k L P B prec S) (hb : Window b) (hz : Huge (glim z))
    (gap : base.log ≺ₙ glim z) (g : Tune prec a) (plate : Plate M d P₀ C D l)
    (ck : 2*C ≤ k) (hη : fee k a (M.load d b + z) ≤ η)
    (bot : ∀ [Tick], Bot L.toMill) :
    Texture.Calibrated (a.lowReel L d bot b).texture (a.lowReel L d bot b).roster η ∧
    Texture.Calibrated (a.highReel L d bot b).texture (a.highReel L d bot b).roster η := by
  obtain ⟨r,h⟩ := radix (degree M) hz gap
  have : ∀ [Tick], NeZero r := by intro; exact ⟨h.pos.ne'⟩
  constructor
  · exact cal_aux e hb hz plate.pos.le ck hη h
      (mod_bits e g (m := S.c) (by intro; omega))
      (a.size_low L d) (plate.choose a L b r).1
  · exact cal_aux e hb hz plate.pos.le ck hη h
      (mod_bits e g (m := S.f) (by intro; omega))
      (a.size_high L d) (plate.choose a L b r).2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
