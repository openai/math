module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Reduction modulo pⁿ

Helpers around quotient by `(p)^n`, including detection and integration
by adic completeness.

Also:
* Yoneda-style integration: constructing an element of a complete ring by
  constructing it naturally in test rings where p is nilpotent.
* Adic completeness of power series over a complete ring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open scoped PowerSeries

/-- The ideal `(p)`. -/
abbrev powerIdeal (p : ℕ) (R : Type*) [CommRing R] : Ideal R := Ideal.span {(p : R)}

/-- Reduction modulo `p^n`. -/
abbrev ModPower (p : ℕ) (R : Type*) [CommRing R] (n : ℕ) := R ⧸ powerIdeal p R ^ n

namespace ModPower

universe u
variable (p : ℕ) {R : Type u} {S T : Type*} [CommRing R] [CommRing S] [CommRing T]

lemma mem_iff {n : ℕ} {x : R} : x ∈ powerIdeal p R ^ n ↔ (p : R) ^ n ∣ x := by
  rw [powerIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

section Basic

def mk (n : ℕ) : R →+* ModPower p R n :=
  Ideal.Quotient.mk _

lemma mk_surjective (n : ℕ) : Function.Surjective (mk p (R := R) n) :=
  Ideal.Quotient.mk_surjective

lemma mk_eq_mk {n : ℕ} {x y : R} : mk p n x = mk p n y ↔ (p : R)^n ∣ x-y := by
  rw [mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_iff]


lemma mk_eq_zero {n : ℕ} {x : R} : mk p n x = 0 ↔ (p : R)^n ∣ x := by
  rw [mk, Ideal.Quotient.eq_zero_iff_mem, mem_iff]

variable (R)

lemma algebraMap_eq (n : ℕ) : algebraMap R (ModPower p R n) = mk p n := rfl

lemma mk_algebraMap [Algebra R S] (n : ℕ) (x : R) :
    mk p n (algebraMap R S x) = algebraMap R _ x := rfl

lemma pow_eq_zero (n : ℕ) : (p : ModPower p R n)^n = 0 := by
  rw [← map_natCast (mk p n), ← map_pow, mk_eq_zero]

lemma isNilpotent (n : ℕ) : IsNilpotent (p : ModPower p R n) :=
  ⟨n, pow_eq_zero ..⟩

lemma subsingleton_zero : Subsingleton (ModPower p R 0) :=
  subsingleton_of_zero_eq_one (by simpa using (pow_eq_zero p R 0).symm)

lemma natCast_eq_zero : (p : ModPower p R 1) = 0 := by
  simpa using pow_eq_zero p R 1

variable {p R}

lemma nil_of_hom {n : ℕ} (f : ModPower p R n →+* S) : (p : S)^n = 0 := by
  rw [← map_natCast f, ← map_pow, pow_eq_zero, map_zero]

lemma hom_ext {n : ℕ} {f g : ModPower p R n →+* S}
    (h : ∀ x, f (mk p n x) = g (mk p n x)) : f = g :=
  RingHom.ext ((mk_surjective p n).forall.mpr h)

end Basic


section Maps

variable {n m : ℕ}

/-- Lift a morphism from a reduction. -/
def factor (f : R →+* S) (h : (p : S)^n = 0) :
    ModPower p R n →+* S :=
  Ideal.Quotient.lift _ f (fun x hx => by
    have := map_dvd f ((mem_iff p).mp hx)
    rwa [map_pow, map_natCast, h, zero_dvd_iff] at this)

@[simp] lemma factor_mk (f : R →+* S) (h : (p : S)^n = 0) (x : R) :
    factor p f h (mk p n x) = f x := rfl

lemma factor_comp_mk (f : R →+* S) (h : (p : S)^n = 0) :
    (factor p f h).comp (mk p n) = f := by ext; simp

def map (n : ℕ) (f : R →+* S) : ModPower p R n →+* ModPower p S n :=
  factor p ((mk p n).comp f) (pow_eq_zero ..)

@[simp] lemma map_mk (n : ℕ) (f : R →+* S) (x : R) :
    map p n f (mk p n x) = mk p n (f x) := rfl

lemma map_id (n : ℕ) :
    map p n (RingHom.id R) = RingHom.id _ := by
  apply hom_ext; simp

lemma map_comp (n : ℕ) (g : S →+* T) (f : R →+* S) :
    map p n (g.comp f) = (map p n g).comp (map p n f) := by
  apply hom_ext; simp


/-- Transition to a lower precision. -/
def down (h : m ≤ n) : ModPower p R n →+* ModPower p R m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

@[simp] lemma down_mk (h : m ≤ n) (x : R) :
    down p h (mk p n x) = mk p m x := rfl

lemma down_comp_mk (h : m ≤ n) :
    (down p (R := R) h).comp (mk p n) = mk p m := by ext; simp

lemma down_refl :
    down p (R := R) (le_refl n) = RingHom.id _ := by
  apply hom_ext; simp

lemma down_down {k : ℕ} (h : k ≤ m) (h' : m ≤ n) (x : ModPower p R n) :
    down p h (down p h' x) = down p (h.trans h') x := by
  obtain ⟨_, rfl⟩ := mk_surjective p n x
  simp

lemma down_map (f : R →+* S) (h : m ≤ n) (x : ModPower p R n) :
    down p h (map p n f x) = map p m f (down p h x) := by
  obtain ⟨_, rfl⟩ := mk_surjective p n x
  simp

lemma down_surjective (h : m ≤ n) :
    Function.Surjective (down p (R := R) h) := by
  intro x
  obtain ⟨y, rfl⟩ := mk_surjective p m x
  exact ⟨mk p n y, rfl⟩

lemma down_eq_zero (h : m ≤ n) {x : ModPower p R n} :
    down p h x = 0 ↔ (p : ModPower p R n)^m ∣ x := by
  obtain ⟨y, rfl⟩ := mk_surjective p n x

  constructor
  · rw [down_mk, mk_eq_zero]
    intro hy
    simpa using map_dvd (mk p n) hy
  · intro hy
    simpa [pow_eq_zero] using map_dvd (down p h) hy

lemma ker_down (h : m ≤ n) :
    RingHom.ker (down p (R := R) h) = powerIdeal p _ ^ m := by
  ext x
  rw [RingHom.mem_ker, mem_iff, down_eq_zero]

end Maps


section Completeness

lemma smodEq_iff {x y : R} {n : ℕ} :
    x ≡ y [SMOD (powerIdeal p R ^ n • ⊤ : Ideal R)] ↔ mk p n x = mk p n y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_iff, mk_eq_mk]

lemma ext [IsHausdorff (powerIdeal p R) R] {x y : R}
    (h : ∀ n, mk p n x = mk p n y) : x = y :=
  (IsHausdorff.eq_iff_smodEq (I := powerIdeal p R)).mpr (fun n => (smodEq_iff p).mpr (h n))

lemma hausdorff_iff :
    IsHausdorff (powerIdeal p R) R ↔ ∀ x y : R, (∀ n, mk p n x = mk p n y) → x = y := by
  refine ⟨fun _ _ _ => ext p, fun h => ?_⟩
  rw [isHausdorff_iff]
  simp_rw [smodEq_iff]
  exact fun x => h x 0

variable {p}

/-- Compatible system. -/
def Compatible (f : ∀ n, ModPower p R n) : Prop :=
  ∀ ⦃m n⦄ (h : m ≤ n), down p h (f n) = f m

lemma compatible_of_succ (f : ∀ n, ModPower p R n)
    (h : ∀ n, down p (Nat.le_succ n) (f (n+1)) = f n) : Compatible f := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => rw [down_refl, RingHom.id_apply]
  | succ n hmn ih => rw [← down_down p hmn (Nat.le_succ n), h, ih]


variable (p)

lemma precomplete_iff :
    IsPrecomplete (powerIdeal p R) R ↔
      ∀ f : ∀ n, ModPower p R n, Compatible f → ∃ x, ∀ n, mk p n x = f n := by
  rw [isPrecomplete_iff]
  simp_rw [smodEq_iff]
  constructor
  · intro h f hf
    choose g hg using fun n => mk_surjective p n (f n)
    obtain ⟨x, hx⟩ := h g (fun {m n} hmn => by
      rw [hg, ← down_mk p hmn (g n), hg, hf hmn])
    exact ⟨x, fun n => by rw [← hx, hg]⟩
  · intro h f hf
    obtain ⟨x, hx⟩ := h (fun n => mk p n (f n)) (fun _ _ hmn => (hf hmn).symm)
    exact ⟨x, fun n => (hx n).symm⟩

section

variable {p} [IsPrecomplete (powerIdeal p R) R]

lemma exists_limit {f : ∀ n, ModPower p R n} (h : Compatible f) :
    ∃ x, ∀ n, mk p n x = f n :=
  (precomplete_iff p).mp inferInstance f h

/-- A limit of a compatible system. -/
def limit (f : ∀ n, ModPower p R n) (h : Compatible f) : R :=
  (exists_limit h).choose

@[simp] lemma mk_limit (f : ∀ n, ModPower p R n) (h : Compatible f) (n : ℕ) :
    mk p n (limit f h) = f n :=
  (exists_limit h).choose_spec n

end


section

variable {p} [IsAdicComplete (powerIdeal p R) R]
variable (f : ∀ n, S →+* ModPower p R n)
    (h : ∀ x, Compatible (fun n => f n x))

/-- Integrate a system of ring homomorphisms. -/
def limitHom : S →+* R where
  toFun x := limit _ (h x)
  map_one' := ext p (by simp)
  map_mul' x y := ext p (by simp)
  map_zero' := ext p (by simp)
  map_add' x y := ext p (by simp)

@[simp] lemma mk_limitHom (n : ℕ) (x : S) :
    mk p n (limitHom f h x) = f n x :=
  mk_limit _ (h x) n

end

end Completeness


section Yoneda

/-- Test rings with p nilpotent detect equality in adically separated rings. -/
lemma ext_test [IsHausdorff (powerIdeal p R) R] {x y : R}
    (h : ∀ S : Type u, ∀ [CommRing S] (g : R →+* S), IsNilpotent (p : S) → g x = g y) :
    x = y :=
  ext p (fun n => h _ _ (isNilpotent p R n))

/-- Yoneda-style integration. -/
lemma exists_test [IsPrecomplete (powerIdeal p R) R]
    (v : ∀ {S : Type u} [CommRing S], (R →+* S) → IsNilpotent (p : S) → S)
    (nat : ∀ {S T : Type u} [CommRing S] [CommRing T]
      (g : R →+* S) (f : S →+* T) h k, f (v g h) = v (f.comp g) k) :
    ∃ x : R, ∀ {S : Type u} [CommRing S] (g : R →+* S) h, g x = v g h := by
  let a (n : ℕ) := v (mk p n) (isNilpotent p R n)
  have ha : Compatible a := fun {m n} h =>
    (nat (mk p n) (down p h) _ (isNilpotent p R m)).trans (by rw [down_comp_mk])
  obtain ⟨x, hx⟩ := exists_limit ha
  refine ⟨x, fun {S} _ g h => ?_⟩
  obtain ⟨n, hn⟩ := h
  conv_lhs => rw [← factor_mk p g hn x, hx]
  dsimp only [a]
  rw [nat _ (factor p g hn) _ ⟨n, hn⟩, factor_comp_mk]

end Yoneda


section PowerSeries

open PowerSeries

lemma C_dvd_iff {x : R} {f : R⟦X⟧} :
    C x ∣ f ↔ ∀ i, x ∣ coeff i f := by
  constructor
  · rintro ⟨g, rfl⟩ i
    rw [coeff_C_mul]
    exact dvd_mul_right ..
  · intro h
    choose g hg using h
    refine ⟨PowerSeries.mk g, ?_⟩
    ext i
    rw [coeff_C_mul, coeff_mk, hg]

lemma mk_powerSeries_eq {f g : R⟦X⟧} {n : ℕ} :
    mk p n f = mk p n g ↔ ∀ i, mk p n (coeff i f) = mk p n (coeff i g) := by
  simp_rw [mk_eq_mk, ← map_sub]
  rw [← C_dvd_iff, map_pow, map_natCast]

/-- Identification of the reduction of a power series ring. -/
def seriesEquiv (n : ℕ) : ModPower p R⟦X⟧ n ≃+* (ModPower p R n)⟦X⟧ :=
  RingEquiv.ofBijective
    (factor p (PowerSeries.map (mk p n)) (nil_of_hom C)) (by
      constructor
      · intro x y
        obtain ⟨f, rfl⟩ := mk_surjective p n x
        obtain ⟨g, rfl⟩ := mk_surjective p n y
        rw [factor_mk, factor_mk, mk_powerSeries_eq]
        intro h i
        rw [← coeff_map, ← coeff_map, h]
      · intro f
        obtain ⟨g, rfl⟩ := map_surjective (mk p n) (mk_surjective p n) f
        exact ⟨mk p n g, factor_mk ..⟩)


@[simp] lemma seriesEquiv_mk (n : ℕ) (f : R⟦X⟧) :
    seriesEquiv p n (mk p n f) = PowerSeries.map (mk p n) f := rfl

lemma seriesEquiv_down {m n : ℕ} (h : m ≤ n) (x : ModPower p R⟦X⟧ n) :
    seriesEquiv p m (down p h x) =
      PowerSeries.map (down p h) (seriesEquiv p n x) := by
  obtain ⟨f, rfl⟩ := mk_surjective p n x
  ext i
  rw [down_mk, seriesEquiv_mk, seriesEquiv_mk, coeff_map, coeff_map, coeff_map, down_mk]

lemma seriesEquiv_map (n : ℕ) (f : R →+* S) (x : ModPower p R⟦X⟧ n) :
    seriesEquiv p n (map p n (PowerSeries.map f) x) =
      PowerSeries.map (map p n f) (seriesEquiv p n x) := by
  obtain ⟨g, rfl⟩ := mk_surjective p n x
  ext i
  rw [map_mk, seriesEquiv_mk, seriesEquiv_mk, coeff_map, coeff_map, coeff_map,
      coeff_map, map_mk]

lemma ext_series [IsHausdorff (powerIdeal p R) R] {f g : R⟦X⟧}
    (h : ∀ n, PowerSeries.map (mk p n) f = PowerSeries.map (mk p n) g) :
    f = g := by
  ext i
  exact ext p (fun n => by rw [← coeff_map, ← coeff_map, h n])


lemma exists_series [IsPrecomplete (powerIdeal p R) R]
    (f : ∀ n, (ModPower p R n)⟦X⟧)
    (h : ∀ {m n} (e : m ≤ n), PowerSeries.map (down p e) (f n) = f m) :
    ∃ g : R⟦X⟧, ∀ n, PowerSeries.map (mk p n) g = f n := by
  have hc (i) : Compatible (fun n => coeff i (f n)) :=
    fun {m n} e => by rw [← coeff_map, h e]
  choose g hg using fun i => exists_limit (hc i)
  refine ⟨PowerSeries.mk g, fun n => ?_⟩
  ext i
  rw [coeff_map, coeff_mk, hg]

scoped instance seriesHausdorff [IsHausdorff (powerIdeal p R) R] :
    IsHausdorff (powerIdeal p R⟦X⟧) R⟦X⟧ := by
  rw [hausdorff_iff]
  intro x y h
  exact ext_series p (fun n => by rw [← seriesEquiv_mk, ← seriesEquiv_mk, h])

scoped instance seriesPrecomplete [IsPrecomplete (powerIdeal p R) R] :
    IsPrecomplete (powerIdeal p R⟦X⟧) R⟦X⟧ := by
  rw [precomplete_iff]
  intro f hf
  obtain ⟨g, hg⟩ := exists_series p (fun n => seriesEquiv p n (f n))
    (fun e => by rw [← seriesEquiv_down, hf e])
  exact ⟨g, fun n => (seriesEquiv p n).injective (hg n)⟩


scoped instance seriesAdicComplete [IsAdicComplete (powerIdeal p R) R] :
    IsAdicComplete (powerIdeal p R⟦X⟧) R⟦X⟧ where

end PowerSeries

end ModPower
end OAI.NumberTheory.Transcendence
