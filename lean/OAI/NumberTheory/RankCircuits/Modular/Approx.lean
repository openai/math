module

public import OAI.NumberTheory.RankCircuits.Modular.Mixture

/-!
# Approximation calculus

As for tensor restrictions, tracking two rate losses (height and precision).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

lemma applyK_eq [Fintype Y] (f : X × Y → ℚ) (u : Y → ℚ) (x : X) :
    applyK f u x = ∑ y, f (x,y) * u y := by
  rw [applyK, finsum_eq_sum_of_fintype]

namespace Approx

lemma mono (h : Approx b k r L t M u) (hb : b' ≤ b) (hk : k ≤ k') (hr : r ≤ r') :
    Approx b' k' r' L t M u := by
  obtain ⟨f,m,e⟩ := h
  exact ⟨f, m.mono hk hr, fun x => (e x).mono hb⟩

variable {X' Y' : Type} {L' : Layout S X'} {M' : Layout S Y'}

lemma pull [Finite Y] [Finite Y'] {a : X' → X}
    (h : Approx b k r L t M u) (ha : L'.Local L a)
    (e : Y' ≃ Y) (he : M'.Local M e) :
    Approx b k r L' (t ∘ a) M' (u ∘ e) := by
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Y'
  obtain ⟨f,m,h⟩ := h
  have hh : (L'.prod M').Local (L.prod M) (fun p => (a p.1, e p.2)) :=
    fun s _ _ h => ⟨ha s h.1, he s h.2⟩
  refine ⟨_, m.pull hh, fun x => ?_⟩
  simpa only [Function.comp_apply, applyK_eq, ← e.sum_comp] using h (a x)

lemma pull_eq [Finite Y] [Finite Y'] {t' : X' → ℚ} {u' : Y' → ℚ}
    (h : Approx b k r L t M u)
    (a : X' → X) (ha : L'.Local L a) (e : Y' ≃ Y) (he : M'.Local M e)
    (ht : ∀ x, t' x = t (a x)) (hu : ∀ y, u' y = u (e y)) :
    Approx b k r L' t' M' u' := by
  rw [funext ht, funext hu]
  exact h.pull ha e he

lemma map [Fintype S] [Fintype S'] (h : Approx b k r L t M u)
    (a : S → S') :
    Approx b (k * Fintype.card S) r (L.map a) t (M.map a) u := by
  obtain ⟨f,m,h⟩ := h
  exact ⟨f, by rw [← Layout.map_prod]; exact m.map a, h⟩

variable [Fintype S] [Fintype Y]

lemma spectator [Fintype Z] {d : ℕ} (h : Approx (b + d) k r L t M u)
    (N : Layout S Z) (hv : ∀ z, Small d (v z)) :
    Approx b k r (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  classical
  obtain ⟨f,m,e⟩ := h
  let A := (L.prod N).prod (M.prod N)
  have h₀ : A.Local (L.prod M) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have h₁ : A.Local N (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have h₂ : A.Local N (fun p => p.2.2) := fun _ _ _ h => h.2.2
  refine ⟨_, (m.pull h₀).mul (Pure.eq h₁ h₂).mix, ?_⟩
  rintro ⟨x,z⟩
  rw [applyK_eq, Fintype.sum_prod_type]
  simp only [tmul_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Fintype.sum_ite_eq,
    ← mul_assoc, ← Finset.sum_mul]
  rw [← sub_mul, mul_comm, ← applyK_eq]
  exact Error.mul_left (hv z) (e x)

lemma spectator_left [Fintype Z] {d : ℕ} (h : Approx (b + d) k r L t M u)
    (N : Layout S Z) (hv : ∀ z, Small d (v z)) :
    Approx b k r (N.prod L) (tmul v t) (N.prod M) (tmul v u) :=
  (h.spectator N hv).pull_eq Prod.swap (fun _ _ _ h => ⟨h.2,h.1⟩)
    (Equiv.prodComm Z Y) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => mul_comm ..)

variable [Nonempty S] [Fintype Z]

lemma trans {d : ℕ} (h : Approx (b+1) k r L t M u)
    (h' : Approx (b+1+d+(k*Fintype.card S+r)) k' r' M u N v)
    (hc : Fintype.card Y ≤ 2 ^ d) :
    Approx b (k+k'+d) (r+r') L t N v := by
  obtain ⟨f,m,e⟩ := h
  obtain ⟨g,m',e'⟩ := h'
  have h₁ : ((L.prod N).prod M).Local (L.prod M) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1,h.2⟩
  have h₂ : ((L.prod N).prod M).Local (M.prod N) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((m.pull h₁).mul (m'.pull h₂)).contract hc, fun x => ?_⟩
  rw [← sub_add_sub_cancel (t x) (applyK f u x)]
  apply (e x).add
  rw [applyK_eq, applyK_eq]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun z y => f (x,y) * (g (y,z) * v z)),
    ← Finset.sum_sub_distrib]
  apply Error.sum _ hc
  intro y
  rw [← Finset.mul_sum, ← applyK_eq, ← mul_sub]
  exact Error.mul_left (m.entry _) (e' y)

lemma trans_scale {n c d : ℕ} (hn : 0 < n)
    (h : Approx ((b+1)*n) (k*n) (n/(c*2)) L t M u)
    (h' : Approx ((b+d+k*Fintype.card S+2)*n) (k'*n) (n/(c*2)) M u N v)
    (hc : Fintype.card Y ≤ 2 ^ (d*n)) :
    Approx (b*n) ((k+k'+d)*n) (n/c) L t N v := by
  rw [add_mul, add_mul]
  exact (trans (b := b*n)
    (h.mono (by rw [add_mul]; omega) le_rfl le_rfl)
    (h'.mono (by
      rw [mul_right_comm k, add_mul, add_mul, add_mul]
      have := Nat.div_le_self n (c*2)
      omega) le_rfl le_rfl)
    hc).mono le_rfl le_rfl (by rw [← Nat.div_div_eq_div_mul]; omega)

end Approx
end OAI.NumberTheory.RankCircuits.Modular
