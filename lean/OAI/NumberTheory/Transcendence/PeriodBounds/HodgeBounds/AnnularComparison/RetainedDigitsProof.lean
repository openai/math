module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedDigits
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.ImageSizes

/-!
# Laws of retained digits

*Arithmetic estimates* and *p-adic Schanuel*. Proofs of the coset statements and the joint
independence assertion. Credits the manuscripts and project;
in particular applies the image result in DigitWindows.Index.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates

open Equiv Real DigitWindows Bins OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Alphabet

section

variable [Digit] {I : Type} (K : Region) [Fintype I]
variable {M : Matrix I I ℤ} {h : ℕ}

lemma image [DecidableEq I] (hne : M.det ≠ 0) (hh : level M ≤ h) :
    Covers K M h := by
  intro x
  obtain ⟨z,hz⟩ := opZ_exists K M hne hh x
  rw [opZ_region] at hz
  exact ⟨z,hz⟩

lemma stamp_dbl (x : Columns (I × Bool) K) (i : I) (b : Bool) :
    stamp K (dbl M) x (i,b) = stamp K M (fun j => x (j,b)) i := by
  rw [stamp, stamp, ← opZ_region, ← opZ_region, opZ_apply, opZ_apply]
  exact mv_dbl ..

lemma Covers.double (hc : Covers K M h) : Covers K (dbl M) h := by
  intro x
  choose y hy using fun b => hc (fun j => x (j,b))
  refine ⟨fun ib => y ib.2 ib.1, funext ?_⟩
  rintro ⟨i,b⟩
  rw [stamp_dbl]
  exact congrFun (hy b) i

lemma level_bound [DecidableEq I] (hne : M.det ≠ 0) : level M ≤ M.det.natAbs :=
  (Nat.lt_pow_self Digit.prime.one_lt).le.trans
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) pow_padicValNat_dvd)

variable {K}

/-- Same low digits: difference belongs to the image. -/
lemma Covers.diff (hc : Covers K M h) {z w : Columns I K}
    (same : (K.chop I (atDigit K h) z).1 = (K.chop I (atDigit K h) w).1) :
    z - w ∈ (stamp K M).range := by
  have key (i : I) : ∃ q : Word K, z i - w i = (Digit.val ^ h) • q := by
    have eq := congrArg (fun x => (x i).val) same
    rw [chop_low, chop_low, nLow_atDigit] at eq
    rcases le_total K.len h with H|H
    · rw [min_eq_left H, Nat.mod_eq_of_lt (ZMod.val_lt _),
        Nat.mod_eq_of_lt (ZMod.val_lt _)] at eq
      exact ⟨0, by rw [ZMod.val_injective _ eq, sub_self, smul_zero]⟩
    · rw [min_eq_right H] at eq
      obtain ⟨q,hq⟩ := Nat.modEq_iff_dvd.mp (show (w i).val ≡ (z i).val [MOD Digit.val ^ h]
        from eq.symm)
      refine ⟨↑q, ?_⟩
      simpa [nsmul_eq_mul] using congrArg (Int.cast : ℤ → Word K) hq
  choose x e using key
  rw [show z - w = (Digit.val ^ h) • x by exact funext e]
  exact hc x

/-- Weight formula. -/
lemma shiftLaw_on (y : Columns I K) (z : Columns I K) (h : z - y ∈ (stamp K M).range) :
    (shiftLaw K M y).weight z =
      (Nat.card (stamp K M).ker : ℝ) / Nat.card (Columns I K) := by
  rw [shiftLaw, weight_map_unif]
  obtain ⟨x,hx⟩ : y - z ∈ (stamp K M).range := by
    rw [← neg_sub]
    exact neg_mem h
  rw [← Nat.card_congr ((stamp K M).fiberEquivKer x)]
  congr 2
  apply Nat.card_congr
  exact subtypeEquivRight fun t => by
    change _ ↔ stamp K M t = stamp K M x
    rw [hx, eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm]
    exact eq_comm

lemma shiftLaw_off (y : Columns I K) (z : Columns I K) (h : z - y ∉ (stamp K M).range) :
    (shiftLaw K M y).weight z = 0 := by
  have : IsEmpty {x // y - stamp K M x = z} :=
    ⟨fun ⟨x,e⟩ => h ⟨-x, by rw [map_neg, ← e]; abel⟩⟩
  rw [shiftLaw, weight_map_unif, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

private lemma uniform_snd {X A B : Type} [Finite A] [Alphabet B] (μ : Law X)
    (e : X ≃ A × B) (h : ∀ x y, (e x).1 = (e y).1 → μ.weight x = μ.weight y) :
    μ.map (fun x => (e x).2) = unif B := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofEquiv _ e.symm
  let ν := μ.map (fun x => (e x).2)
  have f (b) : ν.weight b = ∑ a : A, μ.weight (e.symm (a,b)) := by
    rw [Law.weight_map, Law.prob_eq, μ.avg_eq_sum _ (Finset.subset_univ _),
      ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp
  apply Law.ext
  intro b
  change ν.weight b = _
  rw [weight_unif, Nat.card_eq_fintype_card, ← one_div,
      eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)]
  calc
    _ = ∑ _ : B, ν.weight b := by simp [mul_comm]
    _ = ∑ b', ν.weight b' := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [f, f]
      exact Finset.sum_congr rfl fun _ _ => h _ _ (by simp)
    _ = _ := ν.sum_weight (Finset.subset_univ _)

lemma Covers.law (hc : Covers K M h) (y : Columns I K) :
    OffcutLaw K M h y := by
  have key (z w) (e : (K.chop I (atDigit K h) z).1 = (K.chop I (atDigit K h) w).1) :
      (shiftLaw K M y).weight z = (shiftLaw K M y).weight w := by
    by_cases hw : w - y ∈ (stamp K M).range
    · have hz := add_mem (hc.diff e) hw
      rw [sub_add_sub_cancel] at hz
      rw [shiftLaw_on _ _ hz, shiftLaw_on _ _ hw]
    · have hz : z - y ∉ (stamp K M).range := fun k =>
        hw (sub_add_sub_cancel w z y ▸ add_mem (hc.diff e.symm) k)
      rw [shiftLaw_off _ _ hz, shiftLaw_off _ _ hw]
  exact {
    onCoset := ⟨_, div_pos (Nat.cast_pos.mpr (Alphabet.card_pos _))
      (Nat.cast_pos.mpr (Alphabet.card_pos _)), shiftLaw_on y, shiftLaw_off y⟩
    weighsHigh := key
    uniformHigh := uniform_snd _ _ key
  }

variable {X Y A : Type} [Alphabet X] {m : X ≃ Columns I K × A} {e : Y ≃ Columns I K}
    {σ : Perm (X × Y)}

lemma alphabet_right {B : Type} (m : X ≃ B × A) : Alphabet A := by
  apply Alphabet.of_dvd (Y := X)
  rw [Nat.card_congr m, Nat.card_prod]
  exact dvd_mul_left ..

private lemma toShift {f : X → Columns I K} (hf : Fair f)
    (g : X → Columns I K) (y) (e : ∀ x, g x = y - stamp K M (f x)) :
    (unif X).map g = shiftLaw K M y := by
  rw [shiftLaw, ← hf, Law.map_map, funext e]

lemma shifted (hc : IsShear K m e σ M) (y : Y) :
    (unif X).map (fun x => e (σ (x,y)).2) = shiftLaw K M (e y) ∧
    (unif X).map (fun x => e (σ.symm (x,y)).2) = shiftLaw K M (e y) := by
  have := alphabet_right m
  have p := fair_fst.comp (fair_equiv m)
  refine ⟨toShift p _ _ (fun x => (hc x y).2), toShift ((fair_equiv (.neg _)).comp p) _ _ ?_⟩
  intro x
  change _ = e y - stamp K M (-(m x).1)
  have a := hc (σ.symm (x,y)).1 (σ.symm (x,y)).2
  rw [Prod.mk.eta, σ.apply_symm_apply] at a
  obtain ⟨a,b⟩ := a
  rw [← a] at b
  rw [show e y = _ from b, map_neg]
  abel

lemma fair_joint {P Q : Type} [Alphabet Y] [Alphabet P] [Alphabet Q]
    {f : Y → P} {g : X × Y → Q}
    (hf : Fair f) (hg : ∀ y, Fair (fun x => g (x,y))) :
    Fair (fun xy => (f xy.2, g xy)) := by
  refine Law.ext_avg fun t => ?_
  rw [Law.avg_map, unif_prod, unif_prod, Law.avg_prod, Law.avg_prod, Law.avg_comm,
    ← hf, Law.avg_map]
  refine Law.avg_congr fun y _ => ?_
  rw [← hg y, Law.avg_map]

omit [Alphabet X] in
lemma Covers.one_slice (hσ : CrossCold K m e σ M) (hc : Covers K M h)
    (a : A) (y : Y) :
    Fair (fun z => kept K e h (σ (m.symm (z,a), y))) := by
  let g (z) := e (σ (m.symm (z,a), y)).2
  have t (z) : g z = g 0 - stamp K M z := by
    have k := hσ (m.symm (z,a)) (m.symm (0,a)) y
    rw [apply_symm_apply, apply_symm_apply] at k
    simpa only [sub_zero, sub_eq_iff_eq_add, neg_add_eq_sub] using k rfl
  have e := (hc.law (g 0)).uniformHigh
  rw [← toShift fair_id g (g 0) t, Law.map_map] at e
  exact e

lemma Covers.slice (hσ : CrossCold K m e σ M) (hc : Covers K M h) (y : Y) :
    Fair (fun x => kept K e h (σ (x,y))) := by
  have := alphabet_right m
  have z := fair_snd.comp (fair_joint fair_id
    (g := fun za => kept K e h (σ (m.symm za, y)))
    (fun a => hc.one_slice hσ a y))
  simpa only [symm_apply_apply] using z.comp (fair_equiv m)

lemma Covers.independent [Alphabet Y] (hσ : CrossCold K m e σ M) (hc : Covers K M h) :
    Independent K e h σ := by
  have f : Fair (fun xy => (kept K e h xy, kept K e h (σ xy))) :=
    fair_joint ((fair_keep ..).comp (fair_equiv e))
      (g := fun xy => kept K e h (σ xy)) (hc.slice hσ)
  exact ⟨f, by
    simpa only [apply_symm_apply] using!
      (fair_equiv (.prodComm ..)).comp (f.comp (fair_equiv σ.symm))⟩

end

theorem theorem_retainedCoordinates : Theorem :=
  fun _ _ _ => {
    image := fun _ he _ => image _ he
    double := fun _ _ => Covers.double _
    level_bound := fun _ => level_bound
    laws := fun _ _ hc => hc.law
    shifted := shifted
    independent := fun hs _ hc => hc.independent hs
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates
