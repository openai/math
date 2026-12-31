module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Group.Indicator
import Mathlib.Tactic.Ring

/-!
# Payoffs on a grove

Nonnegative supermartingale costs for splitting; payoffs dominated in absolute
value by one such cost. Wallets evaluate payoffs without increasing any cost,
e.g. by splitting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove

variable {R G : Type} [CommRing R] (S : Grove R G)

section

variable (g : G) (b : R)

/-- Fork average at a split. -/
def mix (x y : ℝ) := (1 - S.size g b) * x + S.size g b * y

/-- Fork average at both children. -/
def avg (f : G → ℝ) := S.mix g b (f (S.ker g b)) (f (S.quot g b))

lemma mix_self (x) : S.mix g b x x = x := by unfold mix; ring

lemma mix_mono {x y x' y' : ℝ} (hk : S.size g b < 1 → x ≤ x')
    (hq : 0 < S.size g b → y ≤ y') :
    S.mix g b x y ≤ S.mix g b x' y' := by
  apply add_le_add
  · rcases (S.size_le_one g b).eq_or_lt with h|h
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hk h) (sub_nonneg.mpr h.le)
  · rcases (S.size_nonneg g b).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (hq h) h.le

lemma avg_add (f f' : G → ℝ) : S.avg g b (f + f') = S.avg g b f + S.avg g b f' := by
  simp only [avg, mix, Pi.add_apply]; ring

lemma avg_smul (c : ℝ) (f) : S.avg g b (c • f) = c * S.avg g b f := by
  simp only [avg, mix, Pi.smul_apply, smul_eq_mul]; ring

end

variable (rt : G)

/-- Nonnegative supermartingale below a root. -/
structure Cost (p : G → ℝ) : Prop where
  nonneg {g} : S.Reach rt g → 0 ≤ p g
  split {g} : S.Reach rt g → ∀ b, S.avg g b p ≤ p g

/-- Controlled payoff. -/
def Valid (f : G → ℝ) : Prop :=
  ∃ p, S.Cost rt p ∧ ∀ ⦃g⦄, S.Reach rt g → |f g| ≤ p g

variable {S rt} {p q : G → ℝ}

namespace Cost

lemma reach (h : S.Cost rt p) {g} (r : S.Reach rt g) : S.Cost g p :=
  ⟨fun r' => h.nonneg (r.trans r'), fun r' => h.split (r.trans r')⟩

lemma const {c : ℝ} (h : 0 ≤ c) : S.Cost rt (fun _ => c) :=
  ⟨fun _ => h, fun _ _ => (mix_self ..).le⟩

lemma one : S.Cost rt 1 := const zero_le_one

lemma valid (h : S.Cost rt p) : S.Valid rt p :=
  ⟨_, h, fun _ r => (abs_of_nonneg (h.nonneg r)).le⟩

lemma add (h : S.Cost rt p) (h' : S.Cost rt q) : S.Cost rt (p + q) :=
  ⟨fun r => add_nonneg (h.nonneg r) (h'.nonneg r), fun r b => (avg_add ..).le.trans
    (add_le_add (h.split r b) (h'.split r b))⟩

lemma smul (h : S.Cost rt p) {c : ℝ} (hc : 0 ≤ c) : S.Cost rt (c • p) :=
  ⟨fun r => mul_nonneg hc (h.nonneg r), fun r b => (avg_smul ..).le.trans
    (mul_le_mul_of_nonneg_left (h.split r b) hc)⟩

end Cost

namespace Valid

lemma of_abs_le (h : S.Valid rt p) (hle : ∀ ⦃g⦄, S.Reach rt g → |q g| ≤ |p g|) :
    S.Valid rt q := by
  obtain ⟨_, hc, hp⟩ := h
  exact ⟨_, hc, fun _ r => (hle r).trans (hp r)⟩

lemma const (c : ℝ) : S.Valid rt (fun _ => c) :=
  ⟨_, .const (abs_nonneg c), fun _ _ => le_rfl⟩

lemma zero : S.Valid rt 0 := const 0

lemma one : S.Valid rt 1 := const 1

lemma add (h : S.Valid rt p) (h' : S.Valid rt q) : S.Valid rt (p + q) := by
  obtain ⟨_, hc, hp⟩ := h
  obtain ⟨_, hd, hq⟩ := h'
  exact ⟨_, hc.add hd, fun _ r => (abs_add_le ..).trans (add_le_add (hp r) (hq r))⟩

lemma neg (h : S.Valid rt p) : S.Valid rt (-p) := h.of_abs_le (by simp)

lemma sub (h : S.Valid rt p) (h' : S.Valid rt q) : S.Valid rt (p - q) := h.add h'.neg

lemma smul (h : S.Valid rt p) (c : ℝ) : S.Valid rt (c • p) := by
  obtain ⟨_, hc, hp⟩ := h
  exact ⟨_, hc.smul (abs_nonneg c), fun _ r =>
    (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (hp r) (abs_nonneg _))⟩

lemma indicator (h : S.Valid rt p) (s : Set G) : S.Valid rt (s.indicator p) :=
  h.of_abs_le (fun g _ => by by_cases hg : g ∈ s <;> simp [hg])

end Valid

variable (S rt)

/-- Evaluation of payoffs without increasing any cost. -/
structure Wallet where
  eval : (G → ℝ) →ₗ[ℝ] ℝ
  mono {p q : G → ℝ} : (∀ ⦃g⦄, S.Reach rt g → p g ≤ q g) → eval p ≤ eval q
  one : eval 1 = 1
  le {p : G → ℝ} : S.Cost rt p → eval p ≤ p rt

/-- Evaluate right here. -/
def here : S.Wallet rt where
  eval := { toFun := fun p => p rt, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  mono h := h (.refl _)
  one := rfl
  le _ := le_rfl

/-- Evaluate on two children. -/
def fork (b) (k : S.Wallet (S.ker rt b)) (s : S.Wallet (S.quot rt b)) :
    S.Wallet rt where
  eval :=
    { toFun := fun p => S.mix rt b (k.eval p) (s.eval p)
      map_add' := by intros; simp only [mix,map_add]; ring
      map_smul' := by intros; simp only [mix,map_smul,smul_eq_mul,RingHom.id_apply]; ring }
  mono h := S.mix_mono _ _
    (fun hk => k.mono (fun _ r => h ((Reach.ker hk).trans r)))
    (fun hs => s.mono (fun _ r => h ((Reach.quot hs).trans r)))
  one := by change S.mix _ _ _ _ = _; rw [k.one,s.one,mix_self]
  le h := (S.mix_mono _ _
    (fun hk => k.le (h.reach (.ker hk)))
    (fun hs => s.le (h.reach (.quot hs)))).trans (h.split (.refl _) _)

variable {S rt}

lemma Wallet.cost_bound (w : S.Wallet rt)
    (hc : S.Cost rt q) (hp : ∀ ⦃g⦄, S.Reach rt g → |p g| ≤ q g) :
    |w.eval p| ≤ q rt := by
  apply le_trans _ (w.le hc)
  rw [abs_le, ← map_neg]
  exact ⟨w.mono (fun _ r => (abs_le.mp (hp r)).1), w.mono (fun _ r => (abs_le.mp (hp r)).2)⟩

lemma Valid.pay (h : S.Valid rt p) (w : ∀ g, S.Wallet g) :
    S.Valid rt (fun g => (w g).eval p) := by
  obtain ⟨_,hc,hp⟩ := h
  exact ⟨_, hc, fun g r => (w g).cost_bound (hc.reach r) (fun _ r' => hp (r.trans r'))⟩

lemma fork_eval (g : G) (b : R) (k : S.Wallet (S.ker g b)) (s : S.Wallet (S.quot g b)) (p) :
    (S.fork g b k s).eval p = S.mix g b (k.eval p) (s.eval p) := rfl

lemma here_eval (g : G) (p) : (S.here g).eval p = p g := rfl

/-- On a nilpotent grade, a wallet can finish the splitting so the operator is
zero on every leaf. -/
lemma clear_nil {p : G → ℝ} {b : R} (hp : ∀ g, b ∈ S.ann g → p g = 0)
    (g : G) (n : ℕ) (h : b ^ n ∈ S.ann g) : ∃ w : S.Wallet g, w.eval p ≤ 0 := by
  induction n generalizing g with
  | zero => rw [pow_zero] at h; exact (S.proper g h).elim
  | succ n ih =>
    obtain ⟨w, hw⟩ : ∃ w : S.Wallet (S.quot g b), 0 < S.size g b → w.eval p ≤ 0 := by
      by_cases hb : 0 < S.size g b
      · rw [pow_succ'] at h
        obtain ⟨w,hw⟩ := ih _ (S.quot_mem hb h)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨S.here _, fun hh => (hb hh).elim⟩
    exact ⟨S.fork g b (S.here _) w, (S.mix_mono g b
      (fun hk => (hp _ (S.ker_mem hk)).le) hw).trans (mix_self ..).le⟩

lemma Cost.indicator (h : S.Cost rt p) (s : Set G)
    (hs : ∀ ⦃g i⦄, S.Reach g i → i ∈ s → g ∈ s) :
    S.Cost rt (s.indicator p) := by
  have hp {g} (r : S.Reach rt g) : s.indicator p g ≤ p g := by
    by_cases hg : g ∈ s <;> simp [hg,h.nonneg r]
  constructor
  · intro g r
    by_cases hg : g ∈ s <;> simp [hg,h.nonneg r]
  intro g r b
  by_cases hg : g ∈ s
  · rw [Set.indicator_of_mem hg]
    exact (S.mix_mono _ _ (fun hk => hp (r.trans (.ker hk)))
      (fun hq => hp (r.trans (.quot hq)))).trans (h.split r b)
  · have hzero {i} (r : S.Reach g i) : s.indicator p i = 0 :=
      Set.indicator_of_notMem (mt (hs r) hg) _
    rw [hzero (.refl _)]
    exact (S.mix_mono _ _ (fun hk => (hzero (.ker hk)).le)
      (fun hq => (hzero (.quot hq)).le)).trans (mix_self ..).le

lemma cost_size (x : R) : S.Cost rt (fun g => S.size g x) :=
  ⟨fun _ => S.size_nonneg .., fun _ _ => S.size_split ..⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
