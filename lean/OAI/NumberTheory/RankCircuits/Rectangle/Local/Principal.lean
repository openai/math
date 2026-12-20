module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Fraction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

def atX (x : P.T) : P.F →+* P.F ⧸ Ideal.span {P.ι x} :=
  Ideal.Quotient.mk _

variable {x y : P.T} {a b : P.F}

lemma atX_zero : P.atX x a = 0 ↔ P.ι x ∣ a := by
  rw [atX, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma atX_self (x : P.T) : P.atX x (P.ι x) = 0 := P.atX_zero.mpr dvd_rfl

lemma atX_eq : P.atX x a = P.atX x b ↔ P.ι x ∣ a-b := by
  rw [← sub_eq_zero, ← map_sub, atX_zero]

lemma atX_mono (d : x ∣ y) (h : P.atX y a = P.atX y b) :
    P.atX x a = P.atX x b :=
  P.atX_eq.mpr ((map_dvd P.ι d).trans (P.atX_eq.mp h))

lemma atX_mono_zero (d : x ∣ y) (h : P.atX y a = 0) :
    P.atX x a = 0 :=
  P.atX_zero.mpr ((map_dvd P.ι d).trans (P.atX_zero.mp h))

lemma atX_one (a : P.F) : P.atX 1 a = 0 := by simp [atX_zero]


/-- Saturated profile -/
def Clean (x : P.T) := Bi P.pivot x

lemma clean_one : P.Clean 1 := bi_one P.pivot_reg

lemma Clean.mul {P : WPrism v J} {x y : P.T} (h : P.Clean x) (k : P.Clean y) :
    P.Clean (x*y) := Bi.mul h k

lemma Clean.pow {P : WPrism v J} {x : P.T} (h : P.Clean x) (n : ℕ) :
    P.Clean (x^n) := Bi.pow h n

lemma clean_prod {A : Type} {s : Finset A} {f : A → P.T} (h : ∀ i ∈ s, P.Clean (f i)) :
    P.Clean (∏ i ∈ s, f i) := bi_prod P.pivot_reg h

lemma clean_beta (i) : P.Clean (P.β i) :=
  ((P.beta_pi i).mul (P.beta_U i)).symm

lemma clean_X (j) : P.Clean (P.X j) :=
  ((P.X_pi j).mul (P.X_U j)).symm

lemma atX_ι_zero (h : P.Clean x) : P.atX x (P.ι y) = 0 ↔ x ∣ y := by
  rw [atX_zero]
  refine ⟨?_, map_dvd P.ι⟩
  rintro ⟨z,e⟩
  obtain ⟨n,a,k⟩ := IsLocalization.Away.surj P.pivot z
  exact (Bi.pow (Bi.symm h) n).cancel ⟨a, P.inject (by
    rw [map_mul, map_pow, e, mul_comm, mul_assoc, k, map_mul])⟩

lemma atX_ι (h : P.Clean x) (z : P.T) :
    P.atX x (P.ι y) = P.atX x (P.ι z) ↔ x ∣ y-z := by
  rw [← P.atX_ι_zero h, map_sub,map_sub,sub_eq_zero]

end OAI.NumberTheory.RankCircuits.WPrism
