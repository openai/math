module

public import OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology

/-- Central good levels. -/
structure Stock (L : Level) : Prop where
  good : L.Good
  central : L.Central

/-- Levels additionally neat at p. -/
structure Calm (p : Primes) (L : Level) : Prop extends Stock L where
  neat : L ≤ Level.neat p

variable {p q : Primes} {L : Level}

lemma stock_top : Stock ⊤ := ⟨Level.good_top, Level.central_top⟩

lemma Stock.plus (h : L.Good) : Stock L.plus := ⟨h.plus, L.central_plus⟩

lemma Stock.set (h : Stock L) {U : Subgroup (Kq q)}
    (op : IsOpen (U : Set (Kq q))) (cent : Subgroup.center _ ≤ U) :
    Stock (L.set q U) :=
  ⟨h.good.set op, h.central.set cent⟩

lemma Calm.set (h : Calm p L) (qp : q ≠ p) {U : Subgroup (Kq q)}
    (op : IsOpen (U : Set (Kq q))) (cent : Subgroup.center _ ≤ U) :
    Calm p (L.set q U) := by
  refine ⟨h.toStock.set op cent, fun l => ?_⟩
  by_cases lp : l = p
  · subst l
    simpa [qp.symm] using h.neat p
  · rw [Level.neat_ne lp]
    exact le_top

variable (p)
def blank (L : Level) : Level := L.set p ⊥

def pool (n : ℕ) : Subgroup (Kq p) := ball p n ⊔ Subgroup.center _

def plug (n : ℕ) (L : Level) : Level := L.set p (pool p n)

variable (n : ℕ)

lemma ball_le_pool : ball p n ≤ pool p n := le_sup_left
lemma center_le_pool : Subgroup.center _ ≤ pool p n := le_sup_right
lemma open_pool : IsOpen (pool p n : Set (Kq p)) :=
  Subgroup.isOpen_mono (ball_le_pool ..) (isOpen_ball ..)
lemma pool_anti : Antitone (pool p) := fun _ _ h => sup_le_sup (ball_anti _ h) le_rfl
@[simp] lemma pool_zero : pool p 0 = ⊤ := by simp [pool]

@[simp] lemma blank_self (L) : blank p L p = ⊥ := Level.set_self ..
@[simp] lemma plug_self (L) : plug p n L p = pool p n := Level.set_self ..

variable {p}

@[simp] lemma blank_ne (L) (qp : q ≠ p) : blank p L q = L q := Level.set_ne _ _ _ qp
@[simp] lemma plug_ne (L) (qp : q ≠ p) : plug p n L q = L q := Level.set_ne _ _ _ qp

variable (p)

lemma blank_le (L) : blank p L ≤ L := Level.set_le bot_le
lemma blank_le_plug (L) : blank p L ≤ plug p n L := Level.set_mono le_rfl bot_le
lemma blank_mono : Monotone (blank p) := fun _ _ h => Level.set_mono h le_rfl
lemma plug_anti {m n : ℕ} (h : m ≤ n) (L) : plug p n L ≤ plug p m L :=
  Level.set_mono le_rfl (pool_anti p h)
lemma plug_mono : Monotone (plug p n) := fun _ _ h => Level.set_mono h le_rfl

lemma Stock.plug (h : Stock L) : Stock (plug p n L) :=
  h.set (open_pool ..) (center_le_pool ..)

lemma Stock.calm (h : Stock L) {n : ℕ} (hn : 2 ≤ n) : Calm p (Sys.plug p n L) := by
  refine ⟨h.plug _ _, fun q => ?_⟩
  rcases eq_or_ne q p with rfl | qp
  · rw [plug_self, Level.neat, Level.plus, Level.tiny_self]
    exact pool_anti _ hn
  rw [Level.neat_ne qp]
  exact le_top

lemma exists_calm (h : L.Good) :
    ∃ J : Level, Calm p J ∧ J ≤ L.plus := by
  refine ⟨L.plus ⊓ Level.neat p, ⟨⟨h.plus.inf (Level.good_neat _),
    L.central_plus.inf (Level.central_neat _)⟩, inf_le_right⟩, inf_le_left⟩

variable {p n}
variable {X : Type*} [MulAction GA X] {x : X}

lemma stable_bot : Stable q ⊥ x := by
  rintro k (rfl : k = _)
  simp

lemma fixed_blank :
    Fixed (blank p L) x ↔ ∀ q ≠ p, Stable q (L q) x := by
  rw [blank, fixed_set_iff, and_iff_right stable_bot]

lemma pool_of_ball (c : Centered x) (h : Stable p (ball p n) x) :
    Stable p (pool p n) x := h.sup (c.stable_center _)

lemma fixed_plug (c : Centered x) :
    Fixed (plug p n L) x ↔ Fixed (blank p L) x ∧ Stable p (ball p n) x := by
  rw [plug, fixed_set_iff, fixed_blank, and_comm]
  exact and_congr_right (fun _ => ⟨fun h => h.mono (ball_le_pool ..), pool_of_ball c⟩)

lemma blank_shift (hx : Fixed (blank p L) x) (g : Gq p) :
    Fixed (blank p L) (hereG p g • x) :=
  fixed_blank.mpr (fun q qp => (fixed_blank.mp hx q qp).away qp g)

lemma blank_local (hx : Fixed (blank p L) x) (k : Kq p) :
    Fixed (blank p L) (hereK p k • x) :=
  blank_shift hx (kin p k)

lemma some_ball [AdSmooth X] (p : Primes) (x : X) (b : ℕ) :
    ∃ n ≥ b, Stable p (ball p n) x := by
  obtain ⟨N, -, hx⟩ := exists_fixed_full x
  exact ⟨_, le_max_left .., (hx p).mono (ball_anti _ (le_max_right ..))⟩

lemma some_plug [AdSmooth X] (hx : Fixed (blank p L) x) (c : Centered x) (b : ℕ) :
    ∃ n ≥ b, Fixed (plug p n L) x := by
  obtain ⟨n, nb, hn⟩ := some_ball p x b
  exact ⟨n, nb, (fixed_plug c).mpr ⟨hx, hn⟩⟩

lemma some_calm [AdSmooth X] (p : Primes) (c : Centered x) :
    ∃ L, Calm p L ∧ Fixed L x := by
  obtain ⟨N,-,hx⟩ := exists_fixed_full x
  obtain ⟨J,hj,e⟩ := exists_calm p (Level.good_full N)
  exact ⟨J,hj,(hx.plus c).mono e⟩

lemma Stock.gk_bound (p : Primes) (h : Stock L) :
    ∃ B : ℕ, B ≠ 0 ∧ (p : ℕ) ∣ B ∧
      (∀ n, Level.full (B * (p : ℕ)^n) ≤ Sys.plug p (n+2) L) ∧
      (∀ q : Primes, ¬ (q : ℕ) ∣ B → L q = ⊤) := by
  obtain ⟨N, hn, le⟩ := h.good.exists_full
  refine ⟨N * p.val^2, mul_ne_zero hn (pow_ne_zero _ p.property.ne_zero),
    dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _, ?_, ?_⟩
  · intro n q
    have nz : N * p.val ^ 2 * p.val ^ n ≠ 0 :=
      mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ p.property.ne_zero)) (pow_ne_zero _ p.property.ne_zero)
    by_cases qp : q = p
    · subst q
      have dv : p.val ^ (n+2) ∣ N * p.val^2 * p.val^n :=
        ⟨N, by rw [pow_add]; ac_rfl⟩
      apply (Level.full_anti nz dv p).trans
      rw [Level.full_prime_power, plug_self]
      exact ball_le_pool ..
    rw [plug_ne _ _ qp]
    exact (Level.full_anti nz (dvd_mul_of_dvd_left (dvd_mul_right ..) _) q).trans (le q)
  · intro q hq
    have nq : ¬ q.val ∣ N := fun d => hq (dvd_mul_of_dvd_left d _)
    exact top_unique ((Level.full_of_not_dvd nq).ge.trans (le q))
