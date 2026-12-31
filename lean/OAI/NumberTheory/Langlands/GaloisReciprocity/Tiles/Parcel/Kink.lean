module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Funded
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Lane
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Pan
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Nominal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Sorting across a prime

An addition of two funded operands commutes with specializing
through a lane, except for certain kinks. Their full nominal
area has bounded expense. For forward and flipped lanes we always
test kinks on the source band.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Logic.Langlands.Pulse Real


/-- Lane through one prime. -/
abbrev line (s t : Side) (b c : Band) (p : Nat.Primes) : Lane :=
  ⟨s,b,t,c,shot s p⟩

section

variable {L : Mill} {A : Alphabet}

/-- Cost of failing to sort. -/
def kink (u : Lane) (x y : (L.slot u.s u.b).Flag A) :=
  dist (u.specL L (x+y)) (u.specL L x + u.specL L y)

lemma kink_flip (u : Lane)
    (w : L.Works) (h : u.Legal L) (x y : (L.slot u.t u.c).Flag A) :
    kink u.flip x y = dist (u.specR L (x+y)) (u.specR L x + u.specR L y) := by
  simp only [kink, Lane.specL, Lane.specR, Lane.mag, h.den, Lane.area_flip]
  exact congrArg (fun lens => dist
    ((lens.left.flag (x+y)).scale (u.mag L))
    ((lens.left.flag x).scale (u.mag L) + (lens.left.flag y).scale (u.mag L)))
    (w.sound.lens_flip u.d (u.Y L) (u.X L))

private lemma kink_lip (u : Lane)
    (w : L.Works) (gb : u.b.Good) (gc : u.c.Good) (h : u.Legal L)
    (x y x' y' : (L.slot u.s u.b).Flag A) :
    kink u x y ≤ kink u x' y' + 2 * (dist x x' + dist y y') := by
  refine (dist_triangle4 _ (u.specL L (x'+y')) (u.specL L x' + u.specL L y') _).trans ?_
  rw [dist_comm (_ + _)]
  rw [two_mul, ← add_assoc, add_comm (kink u x' y')]
  exact add_le_add (add_le_add
    ((h.dist_specL w gb gc ..).trans (lip_plus ..)) le_rfl)
    ((lip_plus ..).trans (add_le_add (h.dist_specL w gb gc ..) (h.dist_specL w gb gc ..)))

lemma plus_scale {R : Rack} (x y : R.Flag A) (s : ℝ) :
    (x+y).scale s = x.scale s + y.scale s := by
  exact Score2.ext (congrArg Score.ge (Score.add_scale x.toScore y.toScore s))

private lemma kink_sq (u : Lane) (gb : u.b.Good) (gc : u.c.Good)
    (x y : (L.slot u.s u.b).Flag A) :
    u.den L * kink u x y ^ 2 = u.area L *
      dist ((u.left L).flag (x+y)) ((u.left L).flag x + (u.left L).flag y)^2 := by
  rw [kink, Lane.specL, Lane.specL, Lane.specL, ← plus_scale, Lane.dist_mag_sq gb gc,
    ← mul_assoc, mul_div_cancel₀ _ (Lane.den_pos gb gc _).ne']

variable {s t : Side} {b c : Band}

private lemma kinks (w : L.Works) (gb : b.Good) (gc : c.Good)
    (reg : (b.shape L.D s).Regular)
    (P : Finset Nat.Primes) (leg : ∀ p ∈ P, (line s t b c p).Legal L)
    {x y : (L.slot s b).Flag A}
    {r X Y : ℝ} (pos : 0 ≤ r) (hx : x.InRange (-r) r) (hy : y.InRange (-r) r)
    (tx : (L.fee s b).toll r x ≤ ↑X) (ty : (L.fee s b).toll r y ≤ ↑Y) :
    (∑ p ∈ P, (line s t b c p).den L * kink (line s t b c p) x y ^ 2) ≤
      4 * (r+r) * (X + Y) := by
  have star : Shot.Star (spray s P) (b.shape L.D s) (fun _ => c.shape L.D t) :=
    ⟨fun p => (leg _ p.property).on gb gc,Subtype.val_injective⟩
  have bound := Fee.Charges.defect_dist_sq (w.sound.charges_left _ _ _ star reg)
    (fun _ => Shot.area_nonneg ..)
    (fun i => w.sound.mod_left (star.on i)) pos pos hx hy
  rw [← Finset.sum_attach, ← EReal.coe_le_coe_iff, EReal.coe_mul]
  refine le_trans ?_ (bound.trans (mul_le_mul_of_nonneg_left ?_ ?_))
  · exact EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun p _ =>
      (kink_sq (line s t b c _) gb gc x y).le)
  · rw [EReal.coe_add]
    exact add_le_add tx ty
  · exact_mod_cast (by positivity : 0 ≤ 4 * (r+r))

variable [Scope] [Clock] [Tick]

/-- A quantitative sorting test. -/
def Check (u : Lane) (x y : (L.slot u.s u.b).Flag A) : Prop :=
  √cap * kink u x y ≤ 1

open Classical in
/-- Bad primes. -/
def blacklist (P : Finset Nat.Primes) (t : Side) (c : Band) (x y : (L.slot s b).Flag A) :=
  P.filter fun p => ¬Check (line s t b c p) x y

open Classical in
lemma clean {P : Finset Nat.Primes} {x y : (L.slot s b).Flag A}
    {p : Nat.Primes} (hp : p ∈ P) (h : p ∉ blacklist P t c x y) :
    Check (line s t b c p) x y := by
  simpa [blacklist, hp] using h

open Classical in
private lemma expense (w : L.Works) (gb : b.Good) (gc : c.Good)
    (reg : (b.shape L.D s).Regular)
    (P : Finset Nat.Primes) (leg : ∀ p ∈ P, (line s t b c p).Legal L)
    {x y x' y' : (L.slot s b).Flag A}
    {X Y : ℝ} (hx : x'.InRange (-cap) cap) (hy : y'.InRange (-cap) cap)
    (tx : (L.fee s b).toll cap x' ≤ ↑X) (ty : (L.fee s b).toll cap y' ≤ ↑Y)
    (err : √cap * (dist x x' + dist y y') ≤ 1/4) :
    (∑ p ∈ blacklist P t c x y, (line s t b c p).den L) ≤
      4*cap * (4 * (cap+cap) * (X + Y)) := by
  have pos := zero_le_one.trans cap_ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (kinks w gb gc reg (blacklist P t c x y)
    (fun p hp => leg p (Finset.mem_filter.mp hp).1) pos hx hy tx ty) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hp,test⟩ := Finset.mem_filter.mp hp
  unfold Check at test
  have lip := mul_le_mul_of_nonneg_left
    (kink_lip _ w gb gc (leg p hp) x y x' y') (sqrt_nonneg cap)
  rw [mul_left_comm]
  refine le_mul_of_one_le_right (Lane.den_pos gb gc L).le ?_
  have low : 1 ≤ 2 * √cap * kink (line s t b c p) x' y' := by
    linarith! only [err, lip, not_le.mp test]
  have sq := pow_le_pow_left₀ zero_le_one low 2
  rw [one_pow, mul_pow, mul_pow, sq_sqrt pos] at sq
  norm_num at sq
  exact sq

end

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
  {s t : ∀ [Tick], Side} {b c : ∀ [Tick], Band} {P : ∀ [Tick], Finset Nat.Primes}
  {x y : ∀ [Tick], (L.slot s b).Flag A} {K : ℕ}

private lemma budget
    (w : Often L.Works) (gb : Bench L s b) (gc : Bench L t c)
    (leg : Often (∀ p ∈ P, (line s t b c p).Legal L))
    (hx : Funded K x) (hy : Funded K y) :
    Moderate rate (glim ((∑ p ∈ blacklist P t c x y, (line s t b c p).den L) / b.vol s)) := by
  obtain ⟨x',mx,-,fx,X,M,tx⟩ := hx.proxy w gb
  obtain ⟨y',my,-,fy,Y,N,ty⟩ := hy.proxy w gb
  unfold Fits at fx fy
  have near : Often (√cap * (dist x x' + dist y y') ≤ 1/4) := by
    have t := wide_cap.root.top ((limited_ofNat 4).moderate.mul (mx.add my))
    pulse [t] with t
    have pos := zero_lt_one.trans_le cap_ge
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr pos)
    rw [← mul_assoc, mul_self_sqrt pos.le]
    linarith
  let C : ∀ [Tick], ℝ := 4 * cap * (4 * (cap+cap) * (X+Y))
  have bound : Moderate rate (glim C) := by
    unfold C
    simp only [glim_mul, glim_add, glim_cap, glim_ofNat]
    have four : Moderate rate (4 : HR) := (limited_ofNat 4).moderate
    exact (four.mul moderate_self).mul
      ((four.mul (moderate_self.add moderate_self)).mul (M.add N))
  apply bound.of_abs_le
  pulse [w,gb.good,gc.good,gb.reg,leg,fx,fy,tx,ty,near] with w gb gc reg leg fx fy tx ty ne
  have pos := gb.vol_pos s
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun p _ =>
    (Lane.den_pos (u := line s t b c p) gb gc L).le) pos.le)]
  refine le_trans ?_ (le_abs_self _)
  rw [div_le_iff₀ pos]
  refine (expense w gb gc reg P leg fx fy tx ty ne).trans_eq ?_
  unfold C; ring

/-- In a pool, sorting can fail on only a null set of primes. -/
lemma null_blacklist
    (w : Often L.Works) (gb : Bench L s b) (gc : Bench L t c)
    (leg : Often (∀ p ∈ P, (line s t b c p).Legal L))
    (cheap : Negligible fuel (glim (b.other s / c.m)))
    (hx : Funded K x) (hy : Funded K y) :
    Pan.Null (blacklist P t c x y) := by
  have mc := credit.subpower.moderate.trans (budget w gb gc leg hx hy)
  apply (mc.mul_negligible cheap).mono
  apply leO_of_abs_le
  pulse [gb.good, gc.good] with gb gc
  rw [abs_of_nonneg (Pan.mass_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [Lane.den, Band.singleDen, Band.vol, omega_shot]
  have low := L.D.ge
  have cw := gc.ws
  calc
    _ ≤ L.D.factor * pMass p / c.w := by
      rw [le_div_iff₀ gc.wp, mul_comm (pMass p)]
      exact mul_le_mul_of_nonneg_right (by linarith) (pMass_pos p).le
    _ = _ := by
      unfold pMass
      have := gb.other_pos s; have := gb.mp; have := gc.mp
      field_simp

/-- A rich lane sorts outright. -/
lemma check_vast {p : ∀ [Tick], Nat.Primes}
    (v : Vast L (line s t b c p))
    (hx : Funded K x) (hy : Funded K y) :
    Often (Check (line s t b c p) x y) := by
  by_contra n
  have mc := credit.subpower.moderate.trans
    (budget (P := {p}) v.works v.b v.c (by pulse [v.legal] with h; simpa) hx hy)
  have e : Negligible fuel (1 : HR) := by
    apply (mc.mul_negligible v.funds).mono
    apply leO_of_abs_le
    pulse [v.b.good,v.c.good,often_not.mpr n] with gb gc n
    change |(1:ℝ)| ≤ |(∑ z ∈ blacklist {p} t c x y, (line s t b c z).den L) /
      b.vol s * (b.vol s / (line s t b c p).den L)|
    have eq : blacklist {p} t c x y = {p} := by simp [blacklist, n]
    rw [eq, Finset.sum_singleton, ← inv_div, mul_comm]
    have pos : 0 < b.vol s / (line s t b c p).den L :=
      div_pos (gb.vol_pos _) (Lane.den_pos gb gc L)
    rw [mul_inv_cancel₀ pos.ne']
  exact not_negligible_one e

variable {u : ∀ [Tick], Lane}

lemma sort_left {z r : ∀ [Tick], (L.slot u.s u.b).Flag A} (h : Often (Check u z r)) :
    Hazy (u.specL L (z+r)) (u.specL L z + u.specL L r) := by
  apply hazy_iff.mpr
  apply wide_cap.root.invNegl.mono
  apply leO_of_abs_le
  pulse [h] with h
  rw [abs_of_nonneg dist_nonneg]
  refine le_trans ?_ (le_abs_self _)
  rw [← one_div, le_div_iff₀' (sqrt_pos.mpr (zero_lt_one.trans_le cap_ge))]
  exact h

lemma sort_right {z r : ∀ [Tick], (L.slot u.t u.c).Flag A} (v : Leg L u)
    (h : Often (Check u.flip z r)) :
    Hazy (u.specR L (z+r)) (u.specR L z + u.specR L r) := by
  refine Eq.trans ?_ (sort_left h)
  apply ink_congr
  pulse [v.works,v.legal] with w h
  exact (kink_flip u w h z r).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
