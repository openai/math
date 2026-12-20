module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Axes

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)


@[expose] def pivot := P.pi * P.U

structure FractionRing where
  Obj : Type
  [ring : CommRing Obj]
  [algebra : Algebra P.T Obj]
  [away : IsLocalization.Away P.pivot Obj]

attribute [instance] FractionRing.ring FractionRing.algebra FractionRing.away

def localization : FractionRing P where
  Obj := Localization.Away P.pivot

abbrev F := P.localization.Obj
abbrev ι := algebraMap P.T P.F

lemma pivot_reg : IsRegular P.pivot := P.axes.left.mul P.axes.right

lemma inject : Function.Injective P.ι :=
  IsLocalization.injective P.F <| Submonoid.powers_le.mpr P.pivot_reg.mem_nonZeroDivisors

lemma pivot_unit : IsUnit (P.ι P.pivot) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma pi_unit : IsUnit (P.ι P.pi) :=
  isUnit_of_dvd_unit (map_dvd P.ι (dvd_mul_right _ P.U)) P.pivot_unit

lemma U_unit : IsUnit (P.ι P.U) :=
  isUnit_of_dvd_unit (map_dvd P.ι (dvd_mul_left _ P.pi)) P.pivot_unit

lemma nat_unit_F (n : ℕ) (hne : n ≠ 0) : IsUnit (n : P.F) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow q m hq =>
    rw [Nat.cast_pow]
    apply IsUnit.pow
    obtain rfl|h := eq_or_ne p.val q
    · simpa [pi] using P.pi_unit
    · have h' := (Nat.prime_dvd_prime_iff_eq p.property hq).not.mpr h
      simpa using ((P.nat_unit q h').map (Over.ofL K)).map P.ι
  | coprime a b ha hb _ i j =>
    rw [Nat.cast_mul]
    exact (i (by omega)).mul (j (by omega))

lemma int_unit_F (n : ℤ) (hne : n ≠ 0) : IsUnit (n : P.F) := by
  cases n with
  | ofNat n => exact P.nat_unit_F n (fun e => hne (e ▸ rfl))
  | negSucc n =>
    simpa using (P.nat_unit_F (n+1) (by omega)).neg

private lemma ints (y : Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) :
    IsUnit ((P.ι.comp (Over.ofR _)) y) := by
  obtain ⟨_,d,hd,rfl⟩ := y
  simpa using P.int_unit_F d (nonZeroDivisors.ne_zero hd)

def κ : K →+* P.F :=
  IsLocalization.lift P.ints

lemma κ_of (x : 𝓞 K) : P.κ x = P.ι (Over.ofR _ x) :=
  IsLocalization.lift_eq P.ints x

end OAI.NumberTheory.RankCircuits.WPrism
