module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Payroll
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Auditing -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open DG Test Wall Lab

private theorem unique_polynomial {ι : Type} {S : Test ι} (r : S.Ranked)
    {C : DGCat.{0}} [Stable C] {P : Price C.triCat} {X p q}
    (h : S.Represents P X p) (k : S.Represents P X q) : p = q := by
  let f : ℚ → ℂ := fun x => (x : ℝ)
  have inf := Set.infinite_range_of_injective
    (show Function.Injective f by intro a b e; unfold f at e; exact_mod_cast e)
  apply MvPolynomial.funext_set (fun _ => Set.range f) (fun _ => inf)
  intro x hx
  choose y e using fun i => hx i trivial
  obtain ⟨a,l,z⟩ := r.realize y 1 zero_le_one
  have E : rc (qr y) = x := funext e
  simpa only [l,z,E,Complex.ofReal_one, one_mul] using (h a).symm.trans (k a)

open Counter.Covenant

theorem payrollLaw [ReliefLaw] [Test.TariffLaw] : PayrollLaw where
  audited {R S σ _ Q T m C _ P a n} r p v := by
    have cf d X : Confined Q T m d X ↔ (cash Q T m P a).sp d X :=
      exists_congr fun _ => and_congr_right' (ReliefLaw.dark _ _)
    have e := (r.priced p).represents
    have rk := r.toRanked
    have ip X q : T.Represents P X q ↔ (cash Q T m P a).home.P.χ X = q :=
      ⟨unique_polynomial rk (e X), by rintro rfl; exact e X⟩
    refine ⟨rk, cf, ip, fun hs =>
      accrue_iff v.register.laws v.top hs (v.register.reads hs) cf ip⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
