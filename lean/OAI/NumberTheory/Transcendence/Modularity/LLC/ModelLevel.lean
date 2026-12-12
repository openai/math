module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Principal level indices

We use principal levels divisible by 4 or 5. Over characteristic q, we
only use levels `Safe q`, i.e. whose prime-to-q part still satisfies
this condition.
-/
@[expose] public section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

/-- Neat level for full-level modular curves. -/
@[ext]
structure Lvl where
  val : ℕ
  pos : 0 < val
  neat : 4 ∣ val ∨ 5 ∣ val
deriving DecidableEq

instance : Coe Lvl ℕ := ⟨Lvl.val⟩

namespace Lvl

variable {m n : Lvl}

/-- Positive multiple of a level. -/
def lift (m : Lvl) (d : ℕ) (pos : 0 < d) (h : (m : ℕ) ∣ d) : Lvl :=
  ⟨d, pos, m.neat.imp (dvd_trans · h) (dvd_trans · h)⟩

instance : SemilatticeSup Lvl where
  le m n := (m : ℕ) ∣ n
  le_refl m := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := Lvl.ext <| Nat.dvd_antisymm h h'
  sup m n := m.lift (Nat.lcm m n) (Nat.lcm_pos m.pos n.pos) (Nat.dvd_lcm_left ..)
  le_sup_left _ _ := Nat.dvd_lcm_left ..
  le_sup_right _ _ := Nat.dvd_lcm_right ..
  sup_le _ _ _ := Nat.lcm_dvd

instance : DecidableLE Lvl :=
  fun m n => (inferInstance : Decidable ((m : ℕ) ∣ n))

instance (m : Lvl) : NeZero (m : ℕ) := ⟨m.pos.ne'⟩

theorem dvd_iff_le : (m : ℕ) ∣ n ↔ m ≤ n := .rfl
theorem val_sup : ((m ⊔ n : Lvl) : ℕ) = Nat.lcm m n := rfl
theorem ne (m : Lvl) : (m : ℕ) ≠ 0 := NeZero.ne _

/-- Deepen by a positive factor. -/
def mul (m : Lvl) (k : ℕ) (hk : 0 < k) : Lvl :=
  m.lift (m * k) (Nat.mul_pos m.pos hk) (dvd_mul_right ..)

@[simp]
lemma val_mul (m : Lvl) (k : ℕ) (hk) : (m.mul k hk : ℕ) = m * k := rfl

@[simp] lemma le_mul (m : Lvl) (k : ℕ) (hk) : m ≤ m.mul k hk :=
  dvd_mul_right ..

variable {q : Nat.Primes}

/-- Level safe at q: prime-to-q part is a level. -/
def Safe (q : Nat.Primes) (m : Lvl) : Prop :=
  (4 ∣ (m : ℕ) ∧ ¬ (q : ℕ) ∣ 4) ∨ (5 ∣ (m : ℕ) ∧ ¬ (q : ℕ) ∣ 5)

instance : Decidable (Safe q m) := by
  unfold Safe
  infer_instance

lemma Safe.mono (hm : Safe q m) (mn : m ≤ n) : Safe q n :=
  hm.imp (And.imp_left (dvd_trans · mn)) (And.imp_left (dvd_trans · mn))

lemma safe_of_not_dvd (h : ¬ (q : ℕ) ∣ m) : Safe q m :=
  m.neat.imp (fun hm => ⟨hm, fun hh => h (dvd_trans hh hm)⟩)
    (fun hm => ⟨hm, fun hh => h (dvd_trans hh hm)⟩)

/-- A convenient cofinal level constant safe at all q. -/
def twenty : Lvl := ⟨20, by decide, by decide⟩

instance : Inhabited Lvl := ⟨twenty⟩

@[simp] lemma safe_twenty (q : Nat.Primes) : Safe q twenty := by
  by_cases h : (q : ℕ) ∣ 4
  · right
    refine ⟨by decide, fun hh => q.prop.not_dvd_one ?_⟩
    exact Nat.dvd_gcd h hh
  · exact .inl ⟨by decide, h⟩

lemma exists_ge_safe (q : Nat.Primes) (m : Lvl) : ∃ n ≥ m, Safe q n :=
  ⟨m ⊔ twenty, le_sup_left, (safe_twenty q).mono le_sup_right⟩

/-- Exponent at q. -/
def depth (q : Nat.Primes) (m : Lvl) : ℕ :=
  (m : ℕ).factorization q

lemma le_depth_iff {k : ℕ} : k ≤ m.depth q ↔ (q : ℕ)^k ∣ m :=
  (q.prop.pow_dvd_iff_le_factorization m.ne).symm

lemma depth_eq_zero : m.depth q = 0 ↔ ¬(q : ℕ) ∣ m := by
  rw [← not_iff_not, not_not]
  rw [← ne_eq, ← Nat.one_le_iff_ne_zero, le_depth_iff, pow_one]

lemma depth_mono (q : Nat.Primes) : Monotone (depth q) :=
  fun _ _ h => le_depth_iff.2 (dvd_trans (le_depth_iff.1 le_rfl) h)

lemma le_iff_depth : m ≤ n ↔ ∀ q, m.depth q ≤ n.depth q := by
  refine ⟨fun h q => depth_mono q h, fun he => (Nat.factorization_le_iff_dvd m.ne n.ne).mp fun p => ?_⟩
  by_cases hp : p.Prime
  · exact he ⟨p,hp⟩
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

@[simp]
lemma depth_sup (m n : Lvl) (q) : (m ⊔ n).depth q = max (m.depth q) (n.depth q) := by
  simp [depth, val_sup, Nat.factorization_lcm m.ne n.ne]

lemma depth_eq_iff_of_le (h : m ≤ n) : m.depth q = n.depth q ↔ ¬(q : ℕ) ∣ n / m := by
  have hp : 0 < (n:ℕ) / m := Nat.div_pos (Nat.le_of_dvd n.pos h) m.pos
  rw [q.prop.dvd_iff_one_le_factorization hp.ne', Nat.factorization_div (dvd_iff_le.mpr h),
    Finsupp.tsub_apply]
  have := depth_mono q h
  unfold depth at *
  omega

namespace Safe

/-- Level away from q. -/
def away (h : Safe q m) : Lvl :=
  ⟨ordCompl[(q : ℕ)] (m : ℕ), Nat.ordCompl_pos _ m.ne, h.imp
    (fun h => Nat.dvd_ordCompl_of_dvd_not_dvd h.1 h.2)
    (fun h => Nat.dvd_ordCompl_of_dvd_not_dvd h.1 h.2)⟩

lemma not_dvd_away (h : Safe q m) : ¬(q : ℕ) ∣ h.away :=
  Nat.not_dvd_ordCompl q.prop m.ne

lemma away_safe (h : Safe q m) : Safe q h.away := safe_of_not_dvd h.not_dvd_away

lemma away_le (h : Safe q m) : h.away ≤ m := Nat.ordCompl_dvd ..

lemma away_mul (h : Safe q m) : h.away * (q : ℕ) ^ m.depth q = (m : ℕ) := by
  rw [mul_comm]
  exact Nat.ordProj_mul_ordCompl_eq_self ..

/-- Level with depth at q replaced by d. -/
def setDepth (h : Safe q m) (d : ℕ) : Lvl :=
  h.away.mul ((q : ℕ)^d) (pow_pos q.prop.pos _)

lemma setDepth_safe (h : Safe q m) (d : ℕ) : Safe q (h.setDepth d) :=
  h.away_safe.mono (le_mul ..)

lemma depth_setDepth (h : Safe q m) (d : ℕ) (r) :
    (h.setDepth d).depth r = if r = q then d else m.depth r := by
  unfold depth setDepth
  rw [val_mul, Nat.factorization_mul h.away.ne (pow_ne_zero _ q.prop.ne_zero),
    Nat.factorization_pow, q.prop.factorization]
  simp [away, Nat.factorization_ordCompl, Finsupp.erase_apply, Finsupp.single_apply]
  by_cases hr : r = q
  · simp [hr]
  · have h' : (r : ℕ) ≠ q := fun h => hr (Subtype.ext h)
    simp [hr, h', h'.symm]

@[simp] lemma depth_setDepth_self (h : Safe q m) (d) : (h.setDepth d).depth q = d := by
  simp [depth_setDepth]

end Safe
end Lvl

/-- Level safe at q. -/
abbrev Safe := Lvl.Safe

end OAI.NumberTheory.Transcendence.Modularity.LLC
