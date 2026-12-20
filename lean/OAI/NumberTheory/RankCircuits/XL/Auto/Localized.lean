module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical

/-!
# Tail Hecke localization

We use an elementwise notion of support at a residual system `t`: for all
sufficiently large primes, a power of the difference of the Hecke operator
and `t` annihilates the element. The exponent may depend on both element
and prime. This definition requires no commutative abstract Hecke algebra
and is particularly useful on locally finite modules with level varying.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (p : Primes) (t : Primes → ℤ_[p])

/-- Diagnostic for non-Eisenstein system of eigenvalues. -/
def Diagnostic : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∃ᶠ q : Primes in cofinite,
    (q.val ≡ 1 [MOD N]) ∧ IsUnit (t q - (q.val+1 : ℤ_[p]))

variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]

def deviation (q : Primes) : Module.End ℤ_[p] X :=
  HecL q ℤ_[p] - t q • LinearMap.id

lemma deviation_apply (q : Primes) (x : X) :
    deviation p t q x = Hec q x - t q • x := rfl

/-- Generalized eigen condition. -/
def nilAt (q : Primes) (x : X) : Prop :=
  ∃ n : ℕ, (deviation p t q ^ n) x = 0

/-- Tail support. -/
def Localized (x : X) : Prop :=
  ∀ᶠ q in cofinite, nilAt p t q x


variable {p t} {q : Primes} {x y : X}

lemma nilAt.eventually (h : nilAt p t q x) :
    ∀ᶠ n : ℕ in atTop, (deviation p t q ^ n) x = 0 := by
  obtain ⟨n,h⟩ := h
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.sub_add_cancel hm, pow_add, Module.End.mul_apply, h, map_zero]

lemma nilAt.of_eigen (h : Hec q x = t q • x) :
    nilAt p t q x :=
  ⟨1, by rw [pow_one, deviation_apply, h, sub_self]⟩

lemma nilAt.zero : nilAt p t q (0 : X) :=
  ⟨0, map_zero _⟩

lemma nilAt.add (hx : nilAt p t q x) (hy : nilAt p t q y) :
    nilAt p t q (x+y) := by
  obtain ⟨n,e,f⟩ := (hx.eventually.and hy.eventually).exists
  exact ⟨n, by rw [map_add, e, f, add_zero]⟩

lemma nilAt.smul (hx : nilAt p t q x) (a : ℤ_[p]) :
    nilAt p t q (a • x) := by
  obtain ⟨n,e⟩ := hx
  exact ⟨n, by rw [map_smul, e, smul_zero]⟩

lemma Localized.of_eigen (h : ∀ᶠ q in cofinite, Hec q x = t q • x) :
    Localized p t x :=
  h.mono fun _ => nilAt.of_eigen

lemma Localized.zero : Localized p t (0 : X) :=
  Eventually.of_forall fun _ => nilAt.zero

lemma Localized.add (hx : Localized p t x) (hy : Localized p t y) :
    Localized p t (x+y) :=
  (Filter.Eventually.and hx hy).mono fun _ h => h.1.add h.2

lemma Localized.smul (hx : Localized p t x) (a : ℤ_[p]) :
    Localized p t (a • x) :=
  Filter.Eventually.mono hx fun _ h => h.smul a

lemma Localized.neg (hx : Localized p t x) : Localized p t (-x) := by
  simpa using hx.smul (-1)

lemma Localized.sub (hx : Localized p t x) (hy : Localized p t y) :
    Localized p t (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (p t X) in
def localSpace : Submodule ℤ_[p] X where
  carrier := {x | Localized p t x}
  zero_mem' := Localized.zero
  add_mem' := Localized.add
  smul_mem' _ _ h := Localized.smul h _

lemma Localized.sum {ι : Type*} {s : Finset ι} {f : ι → X}
    (h : ∀ i ∈ s, Localized p t (f i)) :
    Localized p t (∑ i ∈ s, f i) :=
  (localSpace p t X).sum_mem h

section

variable {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]

variable (t) in
lemma map_deviation_pow (f : F) (hf : ∀ x, f (Hec q x) = Hec q (f x)) (n : ℕ) (x : X) :
    f ((deviation p t q ^ n) x) = (deviation p t q ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, deviation_apply, map_sub, map_smul, hf, ih]

lemma nilAt.map (h : nilAt p t q x) (f : F) (hf : ∀ x, f (Hec q x) = Hec q (f x)) :
    nilAt p t q (f x) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n, by rw [← map_deviation_pow t f hf, e, map_zero]⟩

lemma Localized.map_tail (h : Localized p t x) (f : F)
    (hf : ∀ᶠ q in cofinite, ∀ x, f (Hec q x) = Hec q (f x)) :
    Localized p t (f x) :=
  (hf.and h).mono (fun _ u => u.2.map f u.1)

lemma Localized.map (h : Localized p t x) (f : F)
    (hf : ∀ (g : GA) x, f (g • x) = g • f x) :
    Localized p t (f x) :=
  h.map_tail f (Eventually.of_forall fun _ => map_Hec _ f hf)

lemma localized_map_iff (f : F)
    (hf : ∀ (g : GA) x, f (g • x) = g • f x)
    (hi : Function.Injective f) :
    Localized p t (f x) ↔ Localized p t x := by
  refine ⟨fun h => Filter.Eventually.mono h ?_, fun h => h.map f hf⟩
  rintro q ⟨n,e⟩
  exact ⟨n, hi (by rw [map_zero, map_deviation_pow _ _ (map_Hec q f hf), e])⟩

end

variable (t)

lemma Sph.deviation_pow (h : Sph q x) (n : ℕ) :
    Sph q ((deviation p t q ^ n) x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, deviation_apply]
    exact ih.hec.sub (ih.smul _)

lemma Sph.shift_deviation_pow (h : Sph q x) (n : ℕ) (g : GA) (hg : evG q g ∈ integral q) :
    g • (deviation p t q ^ n) x = (deviation p t q ^ n) (g • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, deviation_apply]
    rw [smul_sub, (h.deviation_pow t n).shift_hec g hg, smul_comm g (t q), ih]

variable {t}

lemma Localized.shift [AdSmooth X] (h : Localized p t x) (g : GA) :
    Localized p t (g • x) := by
  filter_upwards [h, eventually_sph x, g.eventually_integral] with q hx hs hg
  obtain ⟨n,e⟩ := hx
  exact ⟨n, by rw [← hs.shift_deviation_pow t n g hg, e, smul_zero]⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
