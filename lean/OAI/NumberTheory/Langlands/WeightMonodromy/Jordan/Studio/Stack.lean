module

import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Airbase
public import OAI.NumberTheory.Langlands.LFieldFrobenius
public import OAI.NumberTheory.Langlands.LFieldEnvelope
public import OAI.NumberTheory.Langlands.DiscriminantBound

/-!
# An expanding stack of fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false


open _root_.Filter Module Real _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem exclude {P : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ s : Finset Nat.Primes, ∀ v, v.p ∉ s → P v := by
  have bad : (Set.image FinPlace.p {v | ¬ P v}).Finite :=
    (show {v | ¬ P v}.Finite from h).image _
  exact ⟨bad.toFinset, fun v hv ↦ of_not_not fun hb ↦ hv
    ((Set.Finite.mem_toFinset _).mpr ⟨v,hb,rfl⟩)⟩

structure Budget (K : GField) (n : ℕ) : Prop where
  log_degree : log K.d ≤ (n : ℝ)^2
  log_rd : log (rootDiscr K) ≤ (n : ℝ)^2

private theorem slack (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop, a + b * n ≤ (n : ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (|a| + b))] with n hn hb
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have : a ≤ |a| * n := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hn')
  nlinarith

private theorem budget [PNT.DiscBound] (K : ℕ → GField)
    {s : Finset Nat.Primes} (u : ∀ n, UnramifiedOutside (K n) s)
    (a b : ℝ) (bound : ∀ n, log (K n).d ≤ a + b * n) :
    ∀ᶠ n in atTop, Budget (K n) n := by
  filter_upwards [slack a b,slack (a + ∑ p ∈ s, log p.val) b] with n hd hr
  refine ⟨(bound n).trans hd, ?_⟩
  have ne : 0 < |(discr (K n) : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero _)
  rw [rootDiscr_def, Int.cast_abs, log_rpow ne, mul_comm, ← div_eq_mul_inv]
  apply (PNT.DiscBound.upper (u n)).trans
  exact (add_le_add_left (bound n) _).trans (by rwa [add_right_comm])

structure Stack (ι : ClosureHom ℚ F) (p : ℕ)
    (U : ℕ → OpenSubgroup (AbsGal F))
    (J : GField) (avoid : Finset Nat.Primes) (k C : ℕ) where
  K : ℕ → GField
  mono : Monotone K
  pad : J ≤ K 0
  contains (n) : ι.envelope (U (k+1 + C*n)) ≤ K n
  prime (n) : GField.PrimeTo p (K 0) (K n)
  excl : Finset Nat.Primes
  avoids : avoid ⊆ excl
  unram (n) : UnramifiedOutside (K n) excl
  budget : ∀ᶠ n in atTop, Budget (K n) n

variable (ι : ClosureHom ℚ F) {p : ℕ} {U : ℕ → OpenSubgroup (AbsGal F)}

theorem stack [PNT.DiscBound] (h : Fades p U)
    (J : GField) (avoid : Finset Nat.Primes) (k C : ℕ) :
    Nonempty (Stack ι p U J avoid k C) := by
  let d n := k+1 + C*n
  let K n := J ⊔ ι.envelope (U (d n))
  obtain ⟨s₁,u₁⟩ := exclude (show ∀ᶠ v : FinPlace ℚ in cofinite, v.Unram J ∧
      v.Unram (LField.of ι).normal from
    (FinPlace.almost_every_unram (algebraMap ℚ J)).and
      (FinPlace.almost_every_unram (algebraMap ℚ (LField.of ι).normal)))
  obtain ⟨s₂,u₂⟩ := exclude h.finitely
  have unram (n) : UnramifiedOutside (K n) (avoid ∪ (s₁ ∪ s₂)) := by
    intro v hv
    simp only [Finset.mem_union, not_or] at hv
    obtain ⟨a,b⟩ := u₁ v hv.2.1
    apply (GField.unram_sup ..).mpr
    exact ⟨a, ι.unram_envelope _ (h.normal _) v b
      (fun w e ↦ u₂ w (e.symm ▸ hv.2.2) _)⟩
  refine ⟨⟨K, ?_, le_sup_left, fun _ ↦ le_sup_right, ?_,
    _, Finset.subset_union_left, unram, ?_⟩⟩
  · exact fun _ _ le ↦ sup_le_sup le_rfl (ι.envelope_antitone
      (h.anti (Nat.add_le_add_left (Nat.mul_le_mul_left C le) _)))
  · intro n
    have one : 1 ≤ d 0 := by unfold d; omega
    exact (GField.PrimeTo.refl _ _).sup
      (ι.envelope_primeTo fun x hx ↦ h.isolated _ x (h.anti one hx))
  · obtain ⟨r,bnd⟩ := h.index
    let R := r+1
    let f := finrank ℚ F
    refine budget K unram (log J.d + f * (((k:ℝ)+1)*log R + log f))
      (f*C*log R) (fun n ↦ ?_)
    have bd : (K n).d ≤ J.d * (R ^ d n * f)^f := by
      apply (LField.d_sup_le ..).trans
      apply Nat.mul_le_mul_left
      apply (ι.d_envelope_le _ (h.normal _)).trans
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((bnd _).trans
        (Nat.pow_le_pow_left (Nat.le_succ r) _))) _
    apply le_trans (log_le_log (by exact_mod_cast (K n).d_pos) (Nat.cast_le.mpr bd))
    have hp := J.d_pos
    have fp : 0 < f := finrank_pos
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,
      log_mul (by positivity) (by positivity),log_pow,
      log_mul (by positivity) (by positivity),log_pow]
    unfold d
    push_cast
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
