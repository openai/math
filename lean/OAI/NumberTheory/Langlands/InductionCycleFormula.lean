module

public import OAI.NumberTheory.Langlands.FRep.InductionCharacter
public import OAI.NumberTheory.Langlands.FRep.Expansion

/-!
# Cycle formula for induction

The Euler polynomial for induction is the product of expanded Euler
polynomials for the cycles on the coset space. In characteristic zero we
prove this via traces of powers. Includes an API for the transitive case.
-/

public section

namespace OAI.NumberTheory.Langlands

open RepresentationTheory.Langlands

variable {G H : Type*} [Group G] [Group H]

/-- Cycle presentation of an element's action on the coset space, including
return maps for induction. -/
structure IndCycles (f : H →* G) (g : G) {ι : Type*}
    (d : ι → ℕ) (r : ι → G) (h : ι → H) : Prop where
  pos (i) : 0 < d i
  turn (i) : g ^ d i * r i = r i * f (h i)
  bijective : Function.Bijective (fun p : Σ i, Fin (d i) =>
    (↑(g ^ p.2.val * r p.1) : G ⧸ f.range))

namespace IndCycles

variable {f : H →* G} {g : G} {ι : Type*} {d : ι → ℕ} {r : ι → G} {h : ι → H}
variable (c : IndCycles f g d r h)

include c

theorem turn_pow (i : ι) (m : ℕ) : g ^ (d i * m) * r i = r i * f (h i ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, mul_assoc, c.turn, ← mul_assoc, ih, mul_assoc, pow_succ, map_mul]

theorem turn_pow_mul (i : ι) (j : ℕ) {n : ℕ} (hn : d i ∣ n) :
    g ^ n * (g ^ j * r i) = (g ^ j * r i) * f (h i ^ (n / d i)) := by
  obtain ⟨m, rfl⟩ := hn
  rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_assoc, c.turn_pow, mul_assoc,
    Nat.mul_div_cancel_left _ (c.pos i)]

theorem pow_fix_iff (i : ι) (j n : ℕ) :
    g ^ n • (↑(g ^ j * r i) : G ⧸ f.range) = ↑(g ^ j * r i) ↔ d i ∣ n := by
  change (↑(g ^ n * (g ^ j * r i)) : G ⧸ f.range) = _ ↔ _
  constructor
  · intro e
    obtain ⟨a, ha⟩ := (coset_eq_iff f).mp e.symm
    rw [← mul_assoc (g ^ n), ← pow_add, add_comm, pow_add, mul_assoc, mul_assoc,
      mul_right_inj] at ha
    have base : (↑(g ^ n * r i) : G ⧸ f.range) = ↑(r i) := by rw [← ha, coset_mul_apply]
    conv_lhs at base => rw [← Nat.mod_add_div n (d i), pow_add, mul_assoc, c.turn_pow,
      ← mul_assoc, coset_mul_apply]
    have eq : (⟨i, ⟨n % d i, Nat.mod_lt n (c.pos i)⟩⟩ : Σ i, Fin (d i)) = ⟨i, ⟨0, c.pos i⟩⟩ := by
      apply c.bijective.injective
      simpa using base
    exact Nat.dvd_of_mod_eq_zero (congrArg (fun p => p.2.val) eq)
  · intro hn
    rw [c.turn_pow_mul i j hn, coset_mul_apply]

end IndCycles

theorem IndCycles.transitive {f : H →* G} [f.range.FiniteIndex] {g : G} {d : ℕ} {h : H}
    (hd : d = f.range.index) (hh : f h = g ^ d)
    (hb : ∀ n : ℕ, g ^ n ∈ f.range → d ∣ n) :
    IndCycles f g (fun _ : Unit => d) (fun _ => 1) (fun _ => h) where
  pos _ := by rw [hd, Subgroup.index]; exact Nat.card_pos
  turn _ := by simp [hh]
  bijective := by
    let := Fintype.ofFinite (G ⧸ f.range)
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟩, m⟩ ⟨⟨⟩, n⟩ e
      simp only [mul_one] at e
      wlog hmn : m ≤ n generalizing m n
      · exact (this n m e.symm (le_of_not_ge hmn)).symm
      have hs : g ^ (n.val - m.val) ∈ f.range := by
        have h' := QuotientGroup.eq.mp e
        rwa [show g ^ n.val = g ^ m.val * g ^ (n.val - m.val) by
          rw [← pow_add, Nat.add_sub_of_le hmn], inv_mul_cancel_left] at h'
      have hz := Nat.eq_zero_of_dvd_of_lt (hb _ hs) (lt_of_le_of_lt (Nat.sub_le ..) n.isLt)
      obtain rfl : m = n := Fin.ext (le_antisymm hmn (Nat.sub_eq_zero_iff_le.mp hz))
      rfl
    · simpa [Subgroup.index, Nat.card_eq_fintype_card] using hd

namespace FRep

open Extensions

variable {k : Type} [Field k] (X : FRep k H)
variable {f : H →* G} (hf : Function.Injective f)

include hf

theorem char_cocycle (s : CosetSection f) {g z : G} {h : H} (e : g * z = z * f h) :
    X.char (s.cocycle g ↑z) = X.char h := by
  have hfix : g • (z : G ⧸ f.range) = ↑z := by
    change (↑(g * z) : G ⧸ f.range) = _
    rw [e, coset_mul_apply]
  have hc : s.cocycle g ↑z * s.tail z = s.tail z * h := by
    apply hf
    apply mul_left_cancel (a := s (g • (z : G ⧸ f.range)))
    rw [map_mul, map_mul, ← mul_assoc, s.mul_cocycle, mul_assoc, s.mul_tail, e,
      hfix, ← mul_assoc, s.mul_tail]
  rw [← eq_mul_inv_iff_mul_eq] at hc
  rw [hc, X.char_conj]

variable [f.range.FiniteIndex] {g : G}

section

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {r : ι → G} {h : ι → H}
variable (c : IndCycles f g d r h)

include c

theorem char_ind_cycles (n : ℕ) :
    (X.ind f).char (g ^ n) =
      ∑ i, if d i ∣ n then d i * X.char (h i ^ (n / d i)) else 0 := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  rw [X.char_ind hf default, ← Equiv.sum_comp (Equiv.ofBijective _ c.bijective),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.ofBijective_apply, c.pow_fix_iff]
  by_cases hn : d i ∣ n
  · simp only [ite_eq_left hn, X.char_cocycle hf _ (c.turn_pow_mul i _ hn),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · simp [hn]

variable [CharZero k]

theorem charpoly_ind_cycles :
    (X.ind f).charpoly g = ∏ i, Polynomial.expand k (d i) (X.charpoly (h i)) :=
  charpoly_eq_prod_expand_of_trace _ _ c.pos (fun _ => X) h (X.char_ind_cycles hf c)

theorem euler_ind_cycles :
    (X.ind f).euler g = ∏ i, Polynomial.expand k (d i) (X.euler (h i)) :=
  euler_eq_prod_expand_of_trace _ _ c.pos (fun _ => X) h (X.char_ind_cycles hf c)

theorem roots_ind_cycles [IsAlgClosed k] :
    (X.ind f).roots g = ∑ i, (X.roots (h i)).expandRoots (d i) :=
  roots_eq_sum_expand_of_trace _ _ c.pos (fun _ => X) h (X.char_ind_cycles hf c)

end

variable {d : ℕ} {h : H}
variable (hd : d = f.range.index) (hh : f h = g ^ d)
variable (hb : ∀ n : ℕ, g ^ n ∈ f.range → d ∣ n)

include hd hh hb

theorem char_ind_transitive (n : ℕ) :
    (X.ind f).char (g ^ n) = if d ∣ n then d * X.char (h ^ (n / d)) else 0 := by
  simpa using X.char_ind_cycles hf (IndCycles.transitive hd hh hb) n

variable [CharZero k]

theorem charpoly_ind_transitive :
    (X.ind f).charpoly g = Polynomial.expand k d (X.charpoly h) := by
  simpa using X.charpoly_ind_cycles hf (IndCycles.transitive hd hh hb)

theorem euler_ind_transitive :
    (X.ind f).euler g = Polynomial.expand k d (X.euler h) := by
  simpa using X.euler_ind_cycles hf (IndCycles.transitive hd hh hb)

theorem roots_ind_transitive [IsAlgClosed k] :
    (X.ind f).roots g = (X.roots h).expandRoots d := by
  simpa using X.roots_ind_cycles hf (IndCycles.transitive hd hh hb)

end FRep
end OAI.NumberTheory.Langlands
