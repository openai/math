module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Scales
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Register

/-!
# Calibration cost predicates

All estimates are macro-eventually then cloud-eventually.
These deliberately require only a simple power saving.

* `Budget` asks a cost to be small like `K^{-1+3a}`. This is the
  regime for row tests covered by the calibration.
* `Cheap` means precisely `Budget` after multiplying a raw cost
  (such as a log height) by the thermal unit `t`.
* `Fits` is a size cutoff, used to control the error arising from
  the per-bit `t²` thermal correction.
* A `Rack` fixes on which coordinates a computation will take place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Presentation
open scoped Topology

/-- A prescription of wires. `X n` is the cloud register. -/
abbrev Rack := ℕ → Reg ℕ

abbrev Rack.prod (X Y : Rack) : Rack := fun n => (X n).prod (Y n)

/-- The dimensions on the rack, as reals. -/
def Rack.dim (X : Rack) (n b : ℕ) : ℝ := (X n).dim b

lemma Rack.dim_pos (X : Rack) (n b) : 0 < X.dim n b := (X n).dim_pos b

lemma Rack.one_le_dim (X : Rack) (n b) : 1 ≤ X.dim n b :=
  Nat.one_le_cast.mpr Fintype.card_pos

lemma Rack.dim_prod (X Y : Rack) (n b) :
    (X.prod Y).dim n b = X.dim n b * Y.dim n b :=
  (X n).dim_prod _ _

namespace Plan

variable (p : Plan)

def Bounded (c : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ C

def Budget (c : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ C * p.h n ^ 3 / p.K n

def Cheap (c : ℕ → ℕ → ℝ) : Prop :=
  p.Budget (fun n b => p.t n b * c n b)

def Fits (d : ℕ → ℕ → ℝ) : Prop :=
  p.Bounded (fun n b => p.t n b ^ 2 * p.K n ^ 2 * Real.log (d n b))

def Sized (X : Rack) : Prop := p.Fits X.dim

variable {p}
variable {c d : ℕ → ℕ → ℝ}

private lemma map_scale_mono {n : ℕ} {x y : ℝ} (h : x ≤ y) :
    x * p.h n ^ 3 / p.K n ≤ y * p.h n ^ 3 / p.K n :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_pos (p.h_pos n) _).le) (p.K_pos n).le

lemma Bounded.const (a : ℝ) : p.Bounded (fun _ _ => a) :=
  ⟨a, .of_forall fun _ => .of_forall fun _ => le_rfl⟩

lemma Bounded.mono (hc : p.Bounded c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Bounded d := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a, ?_⟩
  filter_upwards [h, ha] with n hn en
  filter_upwards [hn, en] with b hb eb using hb.trans eb

lemma Bounded.witness (hc : p.Bounded c) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ a := by
  obtain ⟨a,ha⟩ := hc
  exact ⟨max a 1, le_max_right ..,
    ha.mono fun _ hn => hn.mono fun _ hb => hb.trans (le_max_left ..)⟩

lemma Bounded.add (hc : p.Bounded c) (hd : p.Bounded d) :
    p.Bounded (fun n b => c n b + d n b) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨a + w, ?_⟩
  filter_upwards [ha,hw] with n hn en
  filter_upwards [hn,en] with b hb eb using add_le_add hb eb

lemma Budget.zero : p.Budget (fun _ _ => 0) :=
  ⟨0, .of_forall fun _ => .of_forall fun _ => by rw [zero_mul, zero_div]⟩

lemma Budget.mono (hc : p.Budget c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Budget d := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a, ?_⟩
  filter_upwards [h,ha] with n hn en
  filter_upwards [hn,en] with b hb eb using hb.trans eb

lemma Budget.witness (hc : p.Budget c) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      c n b ≤ a * p.h n ^ 3 / p.K n := by
  obtain ⟨a,ha⟩ := hc
  exact ⟨max a 1, le_max_right ..,
    ha.mono fun _ hn => hn.mono fun _ hb => hb.trans (map_scale_mono (le_max_left ..))⟩

lemma Budget.add (hc : p.Budget c) (hd : p.Budget d) :
    p.Budget (fun n b => c n b + d n b) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨a + w, ?_⟩
  filter_upwards [ha,hw] with n hn en
  filter_upwards [hn,en] with b hb eb
  exact (add_le_add hb eb).trans_eq (by rw [add_mul, add_div])

lemma Budget.const_mul (hc : p.Budget c) {m} (h : 0 ≤ m) :
    p.Budget (fun n b => m * c n b) := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨m * a, ha.mono fun _ hn => hn.mono fun _ hb => ?_⟩
  exact (mul_le_mul_of_nonneg_left hb h).trans_eq (by rw [← mul_div_assoc, ← mul_assoc])

lemma Budget.tiny (h : ∀ᶠ n in p.U, Tendsto (c n) cloud (𝓝 0)) : p.Budget c :=
  ⟨1, h.mono fun n hn => hn.eventually (ge_mem_nhds
    (div_pos (mul_pos zero_lt_one (pow_pos (p.h_pos n) _)) (p.K_pos n)))⟩

lemma Budget.weak (hc : p.Budget c) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ p.h n ^ 4 / p.K n := by
  obtain ⟨a,ha⟩ := hc
  filter_upwards [ha,p.h_grows.eventually (eventually_ge_atTop a)] with n hn en
  filter_upwards [hn] with b hb
  rw [show p.h n ^ 4 = p.h n * p.h n ^ 3 from pow_succ' _ _]
  exact hb.trans (map_scale_mono en)

lemma Budget.le_inv (hc : p.Budget c) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ 1 / p.h n ^ 12 := by
  refine hc.weak.mono fun n hn => hn.mono fun _ hb => hb.trans ?_
  rw [div_le_div_iff₀ (p.K_pos n) (pow_pos (p.h_pos n) _), one_mul, ← pow_add]
  exact (p.h_pow_lt n).le

lemma Budget.small (hc : p.Budget c) {ε} (h : 0 < ε) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ ε := by
  have lim : Tendsto (fun n => 1 / p.h n ^ 12) p.U (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp p.h_grows)
  filter_upwards [hc.le_inv, lim.eventually (ge_mem_nhds h)] with n hn en
  exact hn.mono fun _ hb => hb.trans en

lemma Budget.bounded (hc : p.Budget c) : p.Bounded c := ⟨1, hc.small zero_lt_one⟩

lemma Cheap.budget (hc : p.Cheap c) : p.Budget (fun n b => p.t n b * c n b) := hc

lemma Cheap.constCloud (f : ℕ → ℝ) : p.Cheap (fun n _ => f n) :=
  Budget.tiny (.of_forall fun n => by simpa only [zero_mul] using (p.t_small n).mul_const (f n))

lemma Cheap.const (x : ℝ) : p.Cheap (fun _ _ => x) := Cheap.constCloud _

lemma Cheap.add (hc : p.Cheap c) (hd : p.Cheap d) :
    p.Cheap (fun n b => c n b + d n b) := by
  simpa only [Cheap, mul_add] using hc.budget.add hd.budget

lemma Cheap.mono (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Cheap d :=
  hc.budget.mono (h.mono fun n hn => hn.mono fun b hb =>
    mul_le_mul_of_nonneg_left hb (p.t_pos n b).le)

lemma Cheap.const_mul (hc : p.Cheap c) {m} (h : 0 ≤ m) :
    p.Cheap (fun n b => m * c n b) := by
  simpa only [Cheap, mul_left_comm (p.t _ _) m] using hc.budget.const_mul h

lemma Bounded.cheap (hc : p.Bounded c) : p.Cheap c := by
  obtain ⟨a,ha⟩ := hc
  exact (Cheap.const a).mono ha

lemma Fits.constCloud (f : ℕ → ℝ) : p.Fits (fun n _ => f n) := by
  refine Budget.bounded (Budget.tiny (.of_forall fun n => ?_))
  simpa using ((p.t_small n).pow 2).mul_const (p.K n ^ 2) |>.mul_const (Real.log (f n))

lemma Fits.const (x : ℝ) : p.Fits (fun _ _ => x) := Fits.constCloud _

lemma Fits.bounded (hd : p.Fits d) :
    p.Bounded (fun n b => p.t n b ^ 2 * p.K n ^ 2 * Real.log (d n b)) := hd

lemma Fits.mono (hc : p.Fits c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, 0 < d n b ∧ d n b ≤ c n b) : p.Fits d :=
  hc.bounded.mono (h.mono fun _ hn => hn.mono fun _ hb =>
    mul_le_mul_of_nonneg_left (Real.log_le_log hb.1 hb.2)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma Fits.mul (hc : p.Fits c) (hd : p.Fits d) : p.Fits (fun n b => c n b * d n b) := by
  obtain ⟨a,ha,h⟩ := (hc.bounded.add hd.bounded).witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  dsimp only
  by_cases e : c n b * d n b = 0
  · rw [e, Real.log_zero, mul_zero]
    exact zero_le_one.trans ha
  rw [Real.log_mul (left_ne_zero_of_mul e) (right_ne_zero_of_mul e), mul_add]
  exact hb

lemma Fits.congr (hc : p.Fits c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b = d n b) : p.Fits d :=
  hc.bounded.mono (h.mono fun _ hn => hn.mono fun _ hb => by rw [hb])

variable {X Y : Rack}

lemma Sized.fits (h : p.Sized X) : p.Fits X.dim := h

lemma Sized.prod (hx : p.Sized X) (hy : p.Sized Y) : p.Sized (X.prod Y) :=
  (hx.fits.mul hy.fits).congr
    (.of_forall fun _ => .of_forall fun _ => (X.dim_prod Y ..).symm)

lemma Sized.mono (hx : p.Sized X)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, Y.dim n b ≤ X.dim n b) : p.Sized Y :=
  hx.fits.mono (h.mono fun _ hn => hn.mono fun _ hb => ⟨Y.dim_pos .., hb⟩)

lemma Sized.fst (h : p.Sized (X.prod Y)) : p.Sized X :=
  h.mono (.of_forall fun n => .of_forall fun b => by
    rw [X.dim_prod Y]
    exact le_mul_of_one_le_right (X.dim_pos ..).le (Y.one_le_dim ..))

lemma Sized.snd (h : p.Sized (X.prod Y)) : p.Sized Y :=
  h.mono (.of_forall fun n => .of_forall fun b => by
    rw [X.dim_prod Y]
    exact le_mul_of_one_le_left (Y.dim_pos ..).le (X.one_le_dim ..))

end Plan

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
