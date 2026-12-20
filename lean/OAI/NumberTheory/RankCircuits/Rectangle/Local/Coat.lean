module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Box

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

variable {R : Type} [CommRing R] {x y z a b : R}

/-- Powers of z eat factors of x and y at total rate one. -/
def Coat (z x y : R) (m : ℕ) :=
  ∀ n k : ℕ, n + m ≤ k+1 → z^k ∈ box (x^n) y

lemma coat_one (z x : R) : Coat z x 1 0 :=
  fun _ _ _ => box_of_dvd_right _ (one_dvd _)

lemma Coat.insert {m} (h : Coat z x y m) (ha : z ∈ box x a) : Coat z x (a*y) (m+1) := by
  intro n
  induction n with
  | zero =>
    intro k _
    rw [pow_zero]
    exact box_of_dvd _ (one_dvd _)
  | succ n ih =>
    rintro (_|k) hk
    · omega
    have h₁ : x*z^k ∈ box (x^(n+1)) (a*y) := by
      rw [pow_succ', box_comm]
      apply mul_box
      rw [box_comm]
      exact ih k (by omega)
    have h₂ : a*z^k ∈ box (x^(n+1)) (a*y) := mul_box a (h _ _ (by omega))
    obtain ⟨u,v,e⟩ := mem_box.mp ha
    rw [show z^(k+1) = u*(x*z^k) + v*(a*z^k) by linear_combination z^k*e]
    exact add_mem (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ h₂)

lemma Coat.ins_pow {m} (h : Coat z x y m) (n : ℕ) (ha : z ∈ box x a) :
    Coat z x (a^n*y) (n+m) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc, add_right_comm n 1 m]
    exact ih.insert ha

lemma coat_pow (ha : z ∈ box x a) (m : ℕ) : Coat z x (a^m) m := by
  simpa using (coat_one _ _).ins_pow m ha

lemma box_pow (h : z ∈ box x y) {n m k : ℕ} (hk : n+m ≤ k+1) :
    z^k ∈ box (x^n) (y^m) := coat_pow h m n k hk

variable {ι : Type} {s : Finset ι}

lemma coat_prod {f : ι → R} (h : ∀ i ∈ s, z ∈ box x (f i)) (m : ι → ℕ) :
    Coat z x (∏ i ∈ s, (f i)^(m i)) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coat_one z x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact (ih h.2).ins_pow _ h.1


lemma box_mul (h : a ∈ box x y) (k : b ∈ box x z) : a*b ∈ box x (y*z) := by
  obtain ⟨u,v,rfl⟩ := mem_box.mp h
  obtain ⟨w,t,rfl⟩ := mem_box.mp k
  exact mem_box.mpr ⟨x*u*w+u*z*t+y*v*w, v*t, by ring⟩

lemma box_prod {f g : ι → R} (h : ∀ i ∈ s, f i ∈ box x (g i)) :
    (∏ i ∈ s, f i) ∈ box x (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact box_right x 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact box_mul h.1 (ih h.2)


lemma box_eq {u v : R} (hu : IsUnit u) (hv : IsUnit v) (h : x ∣ y*u-z*v) :
    box x y = box x z := by
  obtain ⟨b,e⟩ := h
  obtain ⟨w,w'⟩ := hu.exists_right_inv
  obtain ⟨t,t'⟩ := hv.exists_right_inv
  exact le_antisymm
    (box_le (box_left x z) (mem_box.mpr ⟨b*w,v*w, by linear_combination w*e-y*w'⟩))
    (box_le (box_left x y) (mem_box.mpr ⟨-(b*t),u*t, by linear_combination -t*e-z*t'⟩))

end OAI.NumberTheory.RankCircuits.WPrism
