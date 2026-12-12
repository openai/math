module

public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# Principal PD ideals

A divided power structure on a principal ideal. It is determined by the divided powers
of the generator; all its axioms are polynomial identities (or existential polynomials)
in these. Thus it is stable under completely arbitrary base change. This is useful to extend
a PD ideal on a base to relative differential forms on any scheme, for Frobenius operations
in paper 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

/-- A generator of a principal ideal together with divided powers. -/
@[ext]
structure MainPD (A : Type*) [CommRing A] where
  π : A
  coeff : ℕ → A
  zero : coeff 0 = 1
  one : coeff 1 = π
  mem {n : ℕ} : n ≠ 0 → π ∣ coeff n
  mul (m n : ℕ) : coeff m * coeff n = Nat.choose (m + n) m * coeff (m + n)
  comp (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ a, coeff n = a * π ∧ a ^ m * coeff m = Nat.uniformBell m n * coeff (m * n)

namespace MainPD

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (P : MainPD A)

/-- PD ideal. -/
def ideal : Ideal A := Ideal.span {P.π}

lemma mem_iff {x : A} : x ∈ P.ideal ↔ P.π ∣ x := Ideal.mem_span_singleton

lemma mem_iff' {x : A} : x ∈ P.ideal ↔ ∃ a, x = a * P.π :=
  by simp only [P.mem_iff, dvd_def, mul_comm P.π]

lemma π_mem : P.π ∈ P.ideal := P.mem_iff.2 dvd_rfl

/-- Divided powers. -/
def pow (n : ℕ) (x : A) : A := by
  classical
  exact if hx : x ∈ P.ideal then (P.mem_iff'.mp hx).choose ^ n * P.coeff n else 0

lemma pow_mul (n : ℕ) (a : A) : P.pow n (a * P.π) = a ^ n * P.coeff n := by
  have ha := P.ideal.mul_mem_left a P.π_mem
  unfold pow
  rw [dite_eq_left ha]
  by_cases hn : n = 0
  · simp [hn]
  let b := (P.mem_iff'.mp ha).choose
  have hb : a * P.π = b * P.π := (P.mem_iff'.mp ha).choose_spec
  change b ^ n * _ = _
  obtain ⟨c, hc⟩ := P.mem hn
  rw [hc, ← mul_assoc, ← mul_assoc]
  congr 1
  clear hn hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ]
    rw [mul_assoc b, ih, mul_assoc, mul_left_comm b, ← hb]

lemma pow_π (n : ℕ) : P.pow n P.π = P.coeff n := by
  simpa using P.pow_mul n 1

def pd : DividedPowers P.ideal where
  dpow := P.pow
  dpow_null h := by unfold pow; rw [dite_eq_right h]
  dpow_zero h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.zero, pow_zero, one_mul]
  dpow_one h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.one, pow_one]
  dpow_mem hn h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul]
    exact P.ideal.mul_mem_left _ (P.mem_iff.mpr (P.mem hn))
  dpow_add hx hy := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, rfl⟩ := P.mem_iff'.mp hy
    rw [← add_mul, P.pow_mul, add_pow, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_assoc]
  dpow_mul h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, mul_assoc]
  mul_dpow h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul, ← pow_add, mul_left_comm]
  dpow_comp := by
    intro m n x hn hx
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, hb, h⟩ := P.comp m hn
    rw [P.pow_mul, hb, ← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, ← pow_mul',
      mul_assoc, h, mul_left_comm]

lemma dpow_π (n : ℕ) : P.pd.dpow n P.π = P.coeff n := P.pow_π n

/-- Construct by giving the principal ideal a PD structure. -/
def of (x : A) (D : DividedPowers (Ideal.span {x})) : MainPD A where
  π := x
  coeff n := D.dpow n x
  zero := D.dpow_zero (Ideal.mem_span_singleton.mpr dvd_rfl)
  one := D.dpow_one (Ideal.mem_span_singleton.mpr dvd_rfl)
  mem hn := Ideal.mem_span_singleton.mp (D.dpow_mem hn (Ideal.mem_span_singleton.mpr dvd_rfl))
  mul _ _ := D.mul_dpow (Ideal.mem_span_singleton.mpr dvd_rfl)
  comp m {n} hn := by
    have hx : x ∈ Ideal.span ({x} : Set A) := Ideal.mem_span_singleton.mpr dvd_rfl
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (D.dpow_mem hn hx)
    rw [mul_comm] at ha
    exact ⟨a, ha, by rw [← D.dpow_mul hx, ← ha, D.dpow_comp hn hx]⟩

lemma pd_of (x : A) (D : DividedPowers (Ideal.span {x})) :
    (of x D).pd = D := by
  ext n y hy
  obtain ⟨a, rfl⟩ := (of x D).mem_iff'.mp hy
  rw [(of x D).pd.dpow_mul (of x D).π_mem, D.dpow_mul (of x D).π_mem, dpow_π]
  rfl

/-- Principal PD structure pushes along every ring map. -/
def map (f : A →+* B) : MainPD B where
  π := f P.π
  coeff n := f (P.coeff n)
  zero := by rw [P.zero, map_one]
  one := by rw [P.one]
  mem hn := map_dvd f (P.mem hn)
  mul _ _ := by rw [← map_mul, P.mul, map_mul, map_natCast]
  comp m {n} hn := by
    obtain ⟨a, ha, h⟩ := P.comp m hn
    exact ⟨f a, by rw [ha, map_mul], by rw [← map_pow, ← map_mul, h, map_mul, map_natCast]⟩

@[simp] lemma π_map (f : A →+* B) : (P.map f).π = f P.π := rfl
@[simp] lemma coeff_map (f : A →+* B) (n : ℕ) : (P.map f).coeff n = f (P.coeff n) := rfl
@[simp] lemma ideal_map (f : A →+* B) : (P.map f).ideal = P.ideal.map f := by
  simp [ideal, Ideal.map_span]
@[simp] lemma map_id : P.map (RingHom.id _) = P := rfl
@[simp] lemma map_map (f : A →+* B) (g : B →+* C) :
    (P.map f).map g = P.map (g.comp f) := rfl

lemma compatible (f : A →+* B) {J : Ideal B} (D : DividedPowers J)
    (hmem : f P.π ∈ J) (heq : ∀ n, D.dpow n (f P.π) = f (P.coeff n)) :
    P.pd.IsDPMorphism D f := by
  refine .on_span _ _ rfl (by simpa) ?_
  simp [dpow_π, heq]

lemma isDPMorphism (f : A →+* B) : P.pd.IsDPMorphism (P.map f).pd f :=
  P.compatible f _ (P.map f).π_mem fun n => (P.map f).dpow_π n

lemma map_compatible {f : A →+* B} {g : B →+* C} {I : Ideal C} {D : DividedPowers I}
    (h : P.pd.IsDPMorphism D (g.comp f)) :
    (P.map f).pd.IsDPMorphism D g :=
  .of_comp _ _ _ f g (P.ideal_map f) (P.isDPMorphism f) h

instance : Zero (MainPD A) :=
  ⟨of 0 (by rw [Ideal.span_singleton_eq_bot.mpr rfl]; exact dividedPowersBot A)⟩

@[simp] lemma π_zero : (0 : MainPD A).π = 0 := rfl

lemma eq_zero (h : P.π = 0) : P = 0 := by
  ext n
  · exact h
  · by_cases hn : n = 0
    · simp [hn, MainPD.zero]
    rw [zero_dvd_iff.mp (show 0 ∣ P.coeff n from h ▸ P.mem hn),
      zero_dvd_iff.mp ((0 : MainPD A).mem hn)]

lemma zero_compatible (f : A →+* B) {I : Ideal B} (D : DividedPowers I) :
    (0 : MainPD A).pd.IsDPMorphism D f := by
  refine compatible _ _ _ (by simp) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, MainPD.zero, D.dpow_zero (I.zero_mem)]
  simp [zero_dvd_iff.mp ((0 : MainPD A).mem hn), D.dpow_eval_zero hn]

lemma step (n : ℕ) :
    P.coeff n * P.π = ((n + 1 : ℕ) : A) * P.coeff (n + 1) := by
  rw [← P.one, P.mul]
  simp

/-- Divided powers satisfy the chain rule relative to base constants. -/
lemma chain {M : Type*} [AddCommMonoid M] [Module A M] (D : A → M)
    (der : ∀ x y, D (x * y) = x • D y + y • D x)
    (base : ∀ n, D (P.coeff n) = 0)
    (n : ℕ) {x : A} (hx : x ∈ P.ideal) :
    D (P.pd.dpow (n + 1) x) = P.pd.dpow n x • D x := by
  obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
  have pow (k : ℕ) : D (a ^ (k + 1)) = (a ^ k * ((k + 1 : ℕ) : A)) • D a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', der, ih, ← mul_smul, ← add_smul, ← mul_assoc, ← pow_succ',
        Nat.cast_add (k + 1) 1, mul_add, Nat.cast_one, mul_one]
  rw [P.pd.dpow_mul P.π_mem, P.pd.dpow_mul P.π_mem,
    dpow_π, dpow_π, der, base, smul_zero, zero_add, pow,
    der, show D P.π = 0 from P.one ▸ base 1, smul_zero, zero_add,
    ← mul_smul, ← mul_smul, mul_assoc, P.step]
  rw [mul_comm, mul_assoc]

end MainPD
end OAI.NumberTheory.Transcendence.Deep
