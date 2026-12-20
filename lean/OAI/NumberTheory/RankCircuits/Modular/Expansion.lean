module

public import OAI.NumberTheory.RankCircuits.Modular.Digits

/-!
# From modular approximation to exact expansion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {k m : ℕ} {x y : ℚ}

lemma Small.sub (hx : Small k x) (hy : Small k y) : Small (k+1) (x-y) := by
  constructor
  · rw [pow_succ, mul_two]
    exact (abs_sub ..).trans (add_le_add hx.1 hy.1)
  · rw [sub_mul]
    exact (hx.whole.relax (by omega)).sub (hy.whole.relax (by omega))

lemma Small.intCast {a : ℤ} (h : |a| ≤ 2^k) : Small k (a:ℚ) :=
  Whole.small ⟨a,rfl⟩ (by exact_mod_cast h)

private lemma error_parts (hx : Small k x) {b : ℕ} (h : Error b x) (hp : k+1 ≤ m) :
    ∃ a c : ℤ, |a| ≤ 2^m ∧ |c| ≤ 2^m ∧ x = 2^b * a + c / (2:ℚ)^(b+m) := by
  obtain ⟨a,ha⟩ := h
  let y := x - 2^b * a
  have whole : Whole (y * 2^(b+m)) := by
    unfold y
    rw [sub_mul]
    exact (hx.whole.relax (by omega)).sub
      (((Whole.two_pow _).mul ⟨_,rfl⟩).mul (Whole.two_pow _))
  obtain ⟨c,hc⟩ := whole
  refine ⟨a,c,?_,?_,?_⟩
  · have hh : |(a:ℚ)| ≤ 2^m := calc
      _ ≤ 2^b * |(a:ℚ)| := le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two)
      _ = |x-y| := by
        rw [show x-y = 2^b * a by unfold y; ring, abs_mul,
          abs_of_pos (by positivity : (0:ℚ)<2^b)]
      _ ≤ 2^(k+1) := by
        rw [pow_succ, mul_two]
        apply (abs_sub ..).trans
        exact add_le_add hx.1
          (ha.trans ((inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans
            (one_le_pow₀ one_le_two)))
      _ ≤ _ := pow_le_pow_right₀ one_le_two hp
    exact_mod_cast hh
  · have hh : |(c:ℚ)| ≤ 2^m := by
      rw [← hc, abs_mul, abs_of_pos (by positivity : (0:ℚ)<2^(b+m))]
      refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
      rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact_mod_cast hh
  · rw [← hc, mul_div_cancel_right₀ _ (by positivity)]
    unfold y
    rw [add_sub_cancel]

variable {S X Y : Type}

private lemma errors {b : ℕ} {f : X → ℚ} (hf : ∀ x, Small k (f x))
    (he : ∀ x, Error b (f x)) (hm : k+1 ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (z : I → X → ℤ) (e : I → ℤ),
      Fintype.card I = 2*(m+1) ∧
      (∀ i, |e i| ≤ (b + m : ℕ)) ∧ (∀ i, (∀ x, |z i x| ≤ 1) ∧ (b:ℤ) ≤ |e i|) ∧
      ∀ x, f x = ∑ i, (2:ℚ)^e i * z i x := by
  choose a c ha hc eq using fun x => error_parts (hf x) (he x) hm
  choose A s Aeq using fun x => Digits.signed (ha x)
  choose C t Ceq using fun x => Digits.signed (hc x)
  refine ⟨Fin (m+1) ⊕ Fin (m+1), inferInstance,
    Sum.elim (fun i x => A x i) (fun i x => C x i),
    Sum.elim (fun i => b + (i.val:ℤ)) (fun i => (i.val:ℤ) - (b+m:ℕ)),
    by simp [two_mul], ?_, ?_, ?_⟩
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      exact abs_le.mpr (by omega)
  · rintro (i|i)
    · exact ⟨fun x => s x i, (le_abs_self _).trans' (by simp)⟩
    · exact ⟨fun x => t x i, (neg_le_abs _).trans' (by simp only [Sum.elim_inr]; omega)⟩
  · intro x
    rw [eq, Aeq, Ceq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_add₀ (NeZero.ne (2:ℚ)),
      zpow_sub₀ (NeZero.ne (2:ℚ)), zpow_natCast, mul_assoc, Int.cast_sum,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum, Finset.sum_div,
      div_mul_eq_mul_div]

variable [Fintype S] [Fintype Y]

/-- Exact expansion through trit-local restrictions and exceptions. -/
structure Expansion (L : Layout S X) (t : X → ℤ) (M : Layout S Y) (u : Y → ℤ)
    (b : ℕ) where
  I : Type
  [fin : Fintype I]
  z : I → X → ℤ
  e : I → ℤ
  exact_eq (x : X) : (t x : ℚ) = ∑ i, (2:ℚ) ^ e i * z i x
  valid (i) : TritRes M u L (z i) ∨ ((∀ x, |z i x| ≤ 1) ∧ (b:ℤ) ≤ |e i|)

attribute [instance] Expansion.fin

variable {L : Layout S X} {M : Layout S Y} {t : X → ℤ} {u : Y → ℤ} {b : ℕ}

lemma Approx.expansion {r c d : ℕ}
    (h : Approx b k r L (fun x => t x) M (fun y => u y))
    (ht : ∀ x, |t x| ≤ 2^c) (hu : ∀ y, |u y| ≤ 2^c)
    (hd : Fintype.card Y ≤ 2^d)
    (hm : k*Fintype.card S + r + c + d + 2 ≤ m) :
    ∃ P : Expansion L t M u b,
      Fintype.card P.I ≤ 2^r * (2*k+1)^Fintype.card S + 2*(m+1) ∧
      ∀ i, |P.e i| ≤ (b+m:ℕ) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨I,_,z,e,ci,be,v,eq⟩ := hf.split_res u
  have sm x : Small (k*Fintype.card S+r+c+d+1) (t x - applyK f (fun y => u y) x) := by
    rw [applyK_eq]
    exact ((Small.intCast (ht x)).mono (by omega)).sub
      (Small.sum (fun y _ => (hf.entry _).mul (Small.intCast (hu y))) (by simpa))
  obtain ⟨J,_,z',e',cj,be',v',eq'⟩ := errors sm he hm
  refine ⟨{ I := I ⊕ J, z := Sum.elim z z', e := Sum.elim e e'
            exact_eq := ?_, valid := ?_ }, ?_, ?_⟩
  · intro x
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← eq, ← eq', add_sub_cancel]
  · rintro (i|j)
    · exact .inl (v i)
    · exact .inr (v' j)
  · change Fintype.card (I ⊕ J) ≤ _
    rw [Fintype.card_sum, cj]
    exact Nat.add_le_add_right ci _
  · rintro (i|j)
    · exact (be i).trans (by omega)
    · exact be' j

lemma Expansion.abs {d : ℕ} (P : Expansion L t M u b)
    (hu : ∀ y, |u y| ≤ 1) (hd : Fintype.card Y ≤ 2^d)
    (i : P.I) (x : X) : |(P.z i x : ℚ)| ≤ 2^d := by
  have h : |P.z i x| ≤ 2^d := by
    rcases P.valid i with h | h
    · apply (h.abs hu x).trans
      rw [mul_one]
      exact_mod_cast hd
    · exact (h.1 x).trans (one_le_pow₀ one_le_two)
  exact_mod_cast h

end OAI.NumberTheory.RankCircuits.Modular
