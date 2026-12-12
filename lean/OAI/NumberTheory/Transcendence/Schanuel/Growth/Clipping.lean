module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.MetricSlope
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiagonalClosure
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Envelope
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquareLimits

/-!
# Normalization by clipping and diagonal extraction

At soft pairs D is lower semicontinuous along square limits. On normal classes
square distance separates, and bounded-D regions are complete.

The central lemma is normalization: given trigger pair y,w local and a
possibly radically different reference r with squared distance zero from w,
extract z normal to r with squared distance zero from y.
This works by drying-out at r, with edge mass control by comparison to w.
-/

public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

variable {s t : ℝ} {a b : ℕ → LimitState B X}

private theorem shift_small {ε : ℝ} (hs : 0 < s) (h : sq x y ≤ ofR (2 * s * ε)) :
    D (x.shift (-s)) y ≤ ofR ε := by
  rw [map_mul, map_mul, map_ofNat] at h
  exact le_of_mul_le_mul_left ((D_shift_le x y hs.le).trans h) (by positivity)

theorem thin_sq (hs : 0 ≤ s) (ha : x ≤ y.shift s) (hb : y ≤ x.shift s) :
    sq x y ≤ ofR s * (D x y + D y x) := by
  rw [← sq_diagonal x y]
  have e : D (x ⊔ y) (x ⊓ y) = D x y + D y x := by
    rw [D_of_le (inf_le_left.trans le_sup_left), length_sup, inf_comm, length_inf]; ring
  rw [← e]
  apply sq_le_of_shift (inf_le_left.trans le_sup_left)
  rw [shift_inf]
  exact le_inf (sup_le (le_shift x hs) hb) (sup_le ha (le_shift y hs))

theorem SqLE.shift_le (h : SqLE x y) (hs : 0 < s) : x.shift (-s) ≤ y :=
  (shift_le_of_sq_eq_zero h hs).trans inf_le_right

theorem Soft.lsc (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, D x y ≤ D (a n) (b n) + ofR ε := by
  let d := ε / 3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨t, ht, hf⟩ := h _ hd
  have pos : 0 < 2 * (t/2) * d := by positivity
  filter_upwards [ha _ pos, hb _ pos] with n hn kn
  have hx := shift_small (half_pos ht) ((sq_comm ..).trans_le hn)
  have hy := shift_small (half_pos ht) kn
  have mid : D ((a n).shift (-(t/2))) y ≤ D (a n) (b n) + ofR d := by
    refine (D_triangle _ ((b n).shift (-(t/2))) _).trans ?_
    rw [D_shift]
    exact add_le_add le_rfl hy
  have both := (shifted_triangle x (a n) y _ _).trans (add_le_add hx mid)
  rw [add_halves] at both
  have hs : ofR d + ofR d + ofR d = ofR ε := by
    rw [← map_add, ← map_add]; congr 1; dsimp [d]; ring
  rw [fee] at hf
  linarith

/-- Defect bound persists if right-hand side is trimmed. -/
theorem Soft.lsc_trim (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {g : ι → ℝ} (hc : ∀ n, D (a n) (b n) ≤ trim B.U g) :
    D x y ≤ trim B.U g := by
  rw [← x.represents.D_eq y.represents]
  apply trim_gap
  intro ε hε
  obtain ⟨n, hn⟩ := (h.lsc ha hb hε).exists
  exact ((x.represents.D_eq y.represents).trans_le hn).trans (add_le_add (hc n) le_rfl)

theorem Soft.lsc_real (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {c : ℝ} (hc : ∀ n, D (a n) (b n) ≤ ofR c) :
    D x y ≤ ofR c := by
  rw [← trim_const]
  exact h.lsc_trim ha hb (by simpa)

theorem Soft.lsc_D (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    (hc : ∀ n, D (a n) (b n) ≤ D u v) :
    D x y ≤ D u v := by
  rw [← u.represents.D_eq v.represents] at hc ⊢
  exact h.lsc_trim ha hb hc

theorem Soft.dual_bound (h : Soft x y) (hx : sq u x = 0) (hy : sq v y = 0) :
    D x y ≤ D u v :=
  h.lsc_D (.of_sq_zero hx) (.of_sq_zero hy) fun _ => le_rfl

theorem SqLE.le (h : SqLE x y) (hs : Soft x y) : x ≤ y :=
  le_def.mpr (le_antisymm ((hs.dual_bound (sq_backwards h) (sq_self _)).trans
    (le_def.mp inf_le_right).le) (D_nonneg ..))

theorem Normal.le_iff (h : Normal x y) : x ≤ y ↔ SqLE x y :=
  ⟨SqLE.of_le, fun hs => hs.le h.soft⟩

theorem Normal.eq (h : Normal x y) (hs : sq x y = 0) : x = y :=
  le_antisymm (h.le_iff.mpr (.of_eq hs)) (h.symm.le_iff.mpr (.of_eq (sq_backwards hs)))

/-- Sandwich with possibly foreign stop. -/
theorem Normal.stop_le (h : Normal x y) (hz : z ≤ x) (hs : SqLE z y) : z ≤ y :=
  hs.le ((Soft.of_le hz).trans h.soft)

theorem Normal.le_stop (h : Normal x y) (hz : x ≤ z) (hs : SqLE y z) : y ≤ z :=
  hs.le (h.soft'.trans (.of_le hz))

/-! ## Drying -/

private theorem shift_bound (hx : sq x u = 0) (hy : sq y v = 0)
    (hs : 0 < s) (t : ℝ) :
    D (x.shift (-(s+t))) y ≤ D (u.shift (-t)) v := by
  let m := s / 2
  calc
    _ = D (((x.shift (-m)).shift (-t)).shift (-m)) y := by
      rw [shift_shift, shift_shift]
      congr 2
      dsimp [m]
      ring
    _ ≤ D (((x.shift (-m)).shift (-t)).shift (-m)) (v.shift (-m)) :=
      D_anti_right (shift_le_of_sq_eq_zero (sq_backwards hy) (half_pos hs)) _
    _ ≤ _ := by
      rw [D_shift]
      exact D_mono_left (shift_mono_left (shift_le_of_sq_eq_zero hx (half_pos hs)) _) _

private theorem env (hx : sq x u = 0) (hy : sq y v = 0) (h : Local u v) :
    ∃ L, Envelope x y L := by
  obtain ⟨c, hc⟩ := h.finite
  refine exists_envelope ⟨c, fun s hs => le_trans ?_ hc⟩
  simpa using shift_bound hx hy hs 0

private theorem clean {L : ℝ} (hx : sq x u = 0) (hy : sq y v = 0)
    (h : Envelope x y L) (hd : D u v ≤ ofR L) : Soft u v := by
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := h.approx ε hε
  have h' := shift_bound hx hy (half_pos hs) (s/2)
  rw [add_halves] at h'
  exact ⟨_, half_pos hs, sub_le_iff_le_add'.mpr ((hd.trans hs').trans (add_le_add h' le_rfl))⟩

variable {r : LimitState B X}

private theorem dry_close (h : Local x w) (hr : sq r w = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ s > (0:ℝ), sq (dry r x s) x ≤ ofR ε := by
  obtain ⟨a, ha⟩ := h.finite'
  obtain ⟨b, hb⟩ := h.finite
  let c := max (a+b) 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right ..)
  let s := ε / 2 / c
  have hs : 0 < s := by positivity
  refine ⟨s, hs, ?_⟩
  have dry_zero : sq (dry r x s) (dry w x s) ≤ 0 :=
    (sq_inf_left ..).trans ((sq_sup_left ..).trans hr.le)
  have dry_shift : x ≤ (dry w x s).shift s := by
    simpa using shift_mono_left (show _ ≤ dry w x s from le_dry hs.le) s
  have dl : D (dry w x s) x + D x (dry w x s) ≤ ofR c :=
    (add_le_add ((D_dry_le hs.le).trans ha) ((D_to_dry_le hs.le).trans hb)).trans
      (by rw [← map_add]; exact (algebraMap_strictMono _).monotone (le_max_left ..))
  have sm := (thin_sq hs.le dry_le dry_shift).trans
    (mul_le_mul_of_nonneg_left dl (by positivity))
  rw [← map_mul, show s * c = ε/2 from div_mul_cancel₀ _ hc.ne', map_div₀, map_ofNat] at sm
  exact (sq_triangle _ (dry w x s) _).trans (by linarith)

theorem recorded_sq_left (x : LimitState B X) : Recorded (fun y => sq y x) :=
  ⟨fun i z => dist z (x.rep i) ^ 2, fun h => h.sq_eq x.represents⟩

theorem Normal.unique (h : Normal r x) (k : Normal r y) (hx : sq z x = 0) (hy : sq z y = 0) :
    x = y :=
  (h.symm.trans k).eq (sq_trans (sq_backwards hx) hy)

theorem Normal.normalize (h : Normal r y) (hx : sq x y = 0) :
    LimitState.normalize r x = y := by
  obtain ⟨k, hk⟩ := normalize_of_exists ⟨_,h,hx⟩
  exact k.unique h hk hx

variable [CAT.UL.Free B.U] {l t : ℝ}

theorem sq_closure {l t : ℝ} {P : LimitState B X → Prop} (hp : Test P)
    (h : ∀ ε > (0:ℝ), ∃ y, Band l t y ∧ P y ∧ sq y x ≤ ofR ε) :
    ∃ y, Band l t y ∧ P y ∧ sq y x = 0 := by
  obtain ⟨y, hy, hy'⟩ := diagonal (l := l) (u := t)
    (fun (n : ℕ) y => P y ∧ sq y x ≤ ofR (1/(n+1:ℝ)))
    (fun _ => hp.and ((recorded_sq_left _).test _))
    (fun n => by
      obtain ⟨z,hz,hp,hs⟩ := h (1/(n+1:ℝ)) (by positivity)
      exact ⟨_, hz, fun j hj => ⟨hp, hs.trans ((algebraMap_strictMono _).monotone
        (one_div_le_one_div_of_le (by positivity) (by gcongr)))⟩⟩)
  refine ⟨_, hy, (hy' 0).1, sq_small fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hy' n).2.trans ((algebraMap_strictMono _).monotone hn.le)

/-- Normalization across possibly non-local zero-square change of base. -/
theorem normalize_band (h : Local x w) (hr : sq r w = 0)
    (hb : Band l t r) (hx : Band l t x) :
    Band l t (normalize r x) ∧ Normal r (normalize r x) ∧ sq x (normalize r x) = 0 := by
  obtain ⟨L,hL⟩ := env hr (sq_self x) h.symm
  obtain ⟨R,hR⟩ := env (sq_self x) hr h
  obtain ⟨z,hz,⟨hl,hr'⟩,hs⟩ := sq_closure (l := l) (t := t) (x := x)
    (((recorded_D_right r).test L).and ((recorded_D_left r).test R)) (by
      intro ε he
      obtain ⟨s, hs, hs'⟩ := dry_close h hr ε he
      exact ⟨_, hb.dry hx hs.le,
        ⟨(D_to_dry).trans_le (hL.bound s hs),
         (D_dry hs.le).trans_le (hR.bound s hs)⟩, hs'⟩)
  have hs' := sq_backwards hs
  have n : Normal r z :=
    ⟨⟨⟨_,hl⟩, ⟨_,hr'⟩⟩, clean (sq_self _) hs' hL hl, clean hs' (sq_self _) hR hr'⟩
  rw [n.normalize hs']
  exact ⟨hz,n,hs'⟩

theorem normalization (h : Local x w) (hr : sq r w = 0) :
    Normal r (normalize r x) ∧ sq x (normalize r x) = 0 := by
  obtain ⟨_,_,hb,hx⟩ := exists_band_pair r x
  exact (normalize_band h hr hb hx).2

theorem complete_sq {P : LimitState B X → Prop} (hp : Test P)
    (ha : ∀ n, Band l t (a n)) (h : ∀ n, P (a n))
    (hc : ∀ ε > (0:ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, sq (a m) (a n) ≤ ofR ε) :
    ∃ x, Band l t x ∧ P x ∧ SqLim a x := by
  choose N hN using fun n : ℕ => hc (1/(n+1:ℝ)) (by positivity)
  obtain ⟨y, hy, hy'⟩ := diagonal_seq
    (fun n y => P y ∧ sq y (a (N n)) ≤ ofR (1/(n+1:ℝ)))
    (fun n => hp.and ((recorded_sq_left _).test _))
    a ha
    (fun n => (eventually_ge_atTop (N n)).mono fun m hm => ⟨h _, hN n _ hm _ le_rfl⟩)
  refine ⟨_,hy,(hy' 0).1, fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  have hv := (algebraMap_strictMono (RealGerm B.U)).monotone hn.le
  filter_upwards [eventually_ge_atTop (N n)] with m hm
  refine (sq_triangle _ (a (N n)) _).trans ?_
  rw [sq_comm _ y]
  rw [map_div₀ _ ε, map_ofNat] at hv
  linarith [hN n _ hm _ le_rfl, (hy' n).2]

theorem complete_here_sq {p q : ℝ} (hr : Band 0 1 r) (ha : ∀ n, Band 0 1 (a n))
    (h : ∀ n, D r (a n) ≤ ofR p ∧ D (a n) r ≤ ofR q)
    (hc : ∀ ε > (0:ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, sq (a m) (a n) ≤ ofR ε) :
    ∃ x, Here r x ∧ SqLim a x := by
  obtain ⟨y,hy,⟨hp,hq⟩,hl⟩ := complete_sq
    (((recorded_D_right r).test p).and ((recorded_D_left r).test q))
    ha h hc
  have h' : Local y r := ⟨⟨_,hq⟩,⟨_,hp⟩⟩
  obtain ⟨hb,hn,hs⟩ := normalize_band h' (sq_self _) hr hy
  exact ⟨_,⟨hb,hn⟩, hl.trans hs⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
