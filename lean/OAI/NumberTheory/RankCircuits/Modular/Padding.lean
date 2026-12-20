module

public import OAI.NumberTheory.RankCircuits.Modular.Additivity
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Padding tensor powers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
  {t : X → ℚ} {u : Y → ℚ}

section

variable [Fintype S] [Nonempty S] [Fintype Y]
  {b k r k' r' : ℕ} {Z : Type} [Fintype Z] {N : Layout S Z} {v : Z → ℚ}

lemma Approx.augment {W : Type} [Fintype W]
    (h : Approx (b+k') k r L t M u)
    (N : Layout S Z) (P : Layout S W) {w : W → ℚ}
    (hv : ∀ z, Small k' (v z)) (hc : Fintype.card Z ≤ 2^r')
    (hw : ∃ i, w i = 1) :
    Approx b (k+k') (r+r')
      (L.prod N) (tmul t v) (M.prod P) (tmul u w) := by
  classical
  obtain ⟨i,hi⟩ := hw
  obtain ⟨f,m,e⟩ := h
  let A := (L.prod N).prod (M.prod P)
  have h₁ : A.Local (L.prod M) (fun p => (p.1.1,p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have h₂ : A.Local N (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have h₃ : A.Local P (fun p => p.2.2) := fun _ _ _ h => h.2.2
  refine ⟨_, ((m.pull h₁).mul ((Mixture.entries N hv hc).pull h₂)).mul
    (Pure.eq h₃ (A.local_const P i)).mix, ?_⟩
  rintro ⟨x,z⟩
  rw [applyK_eq, Fintype.sum_prod_type]
  simp only [tmul_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Fintype.sum_ite_eq', hi]
  simp only [mul_right_comm _ (v z), ← Finset.sum_mul]
  rw [← sub_mul, mul_comm, ← applyK_eq]
  exact Error.mul_left (hv z) (e x)

lemma Approx.discard (h : Approx b k r L t (M.prod N) (tmul u v))
    (hv : ∀ z, Small k' (v z)) (hc : Fintype.card Z ≤ 2^r') :
    Approx b (k+k'+r') (r+r') L t M u := by
  obtain ⟨f,m,e⟩ := h
  have h₁ : ((L.prod M).prod N).Local (L.prod (M.prod N))
      (fun p => (p.1.1,p.1.2,p.2)) := fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩
  refine ⟨_, ((m.pull h₁).mul
    ((Mixture.entries N hv hc).pull ((L.prod M).local_snd N))).contract hc,
    fun x => ?_⟩
  specialize e x
  rw [applyK_eq, Fintype.sum_prod_type] at e
  rw [applyK_eq]
  simpa only [tmul_apply, Finset.sum_mul, ← mul_assoc, mul_right_comm _ (v _)] using e

end

lemma repack_mul (L : Layout S X) (t : X → ℚ) (a b : ℕ) :
    ∃ e, (L.pow (a*b)).Local ((L.pow a).pow b)
      (e : (Fin (a*b) → X) ≃ (Fin b → Fin a → X)) ∧
      ∀ x, tpow t (a*b) x = tpow (tpow t a) b (e x) := by
  let r : Fin b × Fin a ≃ Fin (a*b) := Fintype.equivOfCardEq (by simp [mul_comm])
  refine ⟨(r.symm.arrowCongr (Equiv.refl X)).trans (Equiv.curry ..),
    fun _ _ _ h i j => h (r (i,j)), fun x => ?_⟩
  rw [tpow_apply, ← r.prod_comp, Fintype.prod_prod_type]
  rfl

private lemma repack_add (L : Layout S X) (t : X → ℚ) (a b : ℕ) :
    ∃ e, (L.pow (a+b)).Local ((L.pow a).prod (L.pow b))
      (e : (Fin (a+b) → X) ≃ ((Fin a → X) × (Fin b → X))) ∧
      ∀ x, tpow t (a+b) x = tmul (tpow t a) (tpow t b) (e x) := by
  let r : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  refine ⟨(r.symm.arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow ..),
    fun _ _ _ h => ⟨fun i => h (r (.inl i)), fun i => h (r (.inr i))⟩, fun x => ?_⟩
  rw [tpow_apply, ← r.prod_comp, Fintype.prod_sum_type]
  rfl

lemma unit_pow (hu : ∃ y, u y = 1) (n : ℕ) : ∃ y, tpow u n y = 1 := by
  obtain ⟨y,hy⟩ := hu
  exact ⟨fun _ => y, by simp [hy]⟩

lemma whole_pow (ht : ∀ x, Whole (t x)) (n : ℕ) : ∀ x, Whole (tpow t n x) :=
  fun _ => Whole.prod (fun _ _ => ht _)

variable [Finite S] [Nonempty S] [Finite X] [Finite Y]

open Filter

/-- Test comparison along multiples, with period allowed to depend on c. -/
theorem Comparison.of_blocks (ht : ∀ x, Whole (t x)) (hu : ∃ y, u y = 1)
    (h : ∀ c : ℕ, 0 < c → ∃ k p : ℕ, 0 < p ∧ ∀ᶠ n : ℕ in atTop,
      Approx (c*(p*n)) (k*(p*n)) ((p*n)/c)
        (L.pow (p*n)) (tpow t (p*n)) (M.pow (p*n)) (tpow u (p*n))) :
    Comparison L t M u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨d,hd⟩ := Small.exists_forall ht
  intro c hc
  let c' := max (2*(c+d)) (c*2)
  obtain ⟨k,p,hp,h⟩ := h c' (by unfold c'; omega)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨k+d, ?_⟩
  filter_upwards [eventually_ge_atTop (N*p), eventually_ge_atTop (2*p),
    eventually_ge_atTop (Fintype.card X*p*(c*2))] with n hn hn' hn''
  let m := p*(n/p)
  let r := n%p
  have hr : r < p := Nat.mod_lt _ hp
  have e : m+r = n := (Nat.add_comm ..).trans (Nat.mod_add_div ..)
  have hprec : c*n+d*r ≤ c'*m := calc
    _ ≤ (c+d)*n := by rw [add_mul]; gcongr; omega
    _ ≤ (c+d)*(2*m) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [← mul_assoc, mul_comm _ 2]; exact Nat.mul_le_mul_right _ (le_max_left ..)
  have approx := (hN (n/p) ((Nat.le_div_iff_mul_le hp).mpr hn)).mono hprec le_rfl le_rfl
  obtain ⟨f,f1,f2⟩ := repack_add L t m r
  obtain ⟨g,g1,g2⟩ := repack_add M u m r
  rw [← e]
  refine Approx.mono
    ((approx.augment (L.pow r) (M.pow r) (Small.pow_entries hd) (card_words X r)
      (unit_pow hu r)).pull_eq f f1 g g1 f2 g2) (by rw [e]) ?_ ?_
  · rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right m r))
      (Nat.mul_le_mul_left _ (Nat.le_add_left r m))
  · have a := (Nat.mul_le_mul_left (Fintype.card X) hr.le).trans
      ((Nat.le_div_iff_mul_le (show 0 < c*2 by omega)).mpr hn'')
    have b : m/c' ≤ n/(c*2) :=
      (Nat.div_le_div_right (show m ≤ n by omega)).trans
        (Nat.div_le_div_left (le_max_right ..) (by omega))
    rw [e]
    rw [← Nat.div_div_eq_div_mul] at a b
    change m/c' + _ ≤ _
    omega

lemma Comparison.root_base {p : ℕ} (hp : 0 < p)
    (ht : ∀ x, Whole (t x)) (hu : ∃ y, u y = 1)
    (h : Comparison (L.pow p) (tpow t p) (M.pow p) (tpow u p)) :
    Comparison L t M u := by
  refine Comparison.of_blocks ht hu (fun c hc => ?_)
  obtain ⟨k,h⟩ := h.get (c*p) hc
  refine ⟨k,p,hp,h.mono fun n a => ?_⟩
  obtain ⟨f,f1,f2⟩ := repack_mul L t p n
  obtain ⟨g,g1,g2⟩ := repack_mul M u p n
  have hn := Nat.le_mul_of_pos_left n hp
  exact (a.pull_eq f f1 g g1 f2 g2).mono
    (by rw [mul_assoc]) (Nat.mul_le_mul_left _ hn) (Nat.div_le_div_right hn)

end OAI.NumberTheory.RankCircuits.Modular
