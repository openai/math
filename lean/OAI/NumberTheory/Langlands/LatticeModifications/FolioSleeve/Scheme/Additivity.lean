module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Metrics
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Incidence

/-!
# Sum of singletons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum

variable {S : Scheme} {d : Draft} {t : Token} {A : Tokens}

variable (S d)

def debit (A : Tokens) (c : Col) : ℝ :=
  ∑ Y ∈ S.dust d A, width Y c / S.arity Y

lemma as_net (c) :
    S.net d A c = scale d * (width (S.base d A) c - S.debit d A c) := by
  simp [net,breadth,mul_div_assoc,debit,mul_sub,mul_sum,width]

lemma base_one : S.base d {t} = (S.stroke d t).paid := by simp [base]

lemma dust_one : S.dust d {t} = (S.stroke d t).grains := by simp [dust]

lemma sum_dust (φ : Badges → ℝ) :
    ∑ Y ∈ S.dust d A, φ Y = ∑ t ∈ A, ∑ Y ∈ S.dust d {t}, φ Y := by
  simp only [dust_one]
  exact sum_biUnion (fun _ _ _ _ n => Stroke.fresh_grains n)

private lemma sum_base {M} [AddCommMonoid M] (φ : Badge → M) :
    ∑ x ∈ S.base d A, φ x = ∑ t ∈ A, ∑ x ∈ S.base d {t}, φ x := by
  simp only [base_one]
  exact sum_biUnion (fun _ _ _ _ n => (Stroke.fresh n).mono Stroke.paid_sub Stroke.paid_sub)

lemma width_sum (c) :
    width (S.base d A) c = ∑ t ∈ A, width (S.base d {t}) c := by
  simp only [width,Badges.width]
  rw [sum_base,Rat.cast_sum]

lemma debit_sum (c) : S.debit d A c = ∑ t ∈ A, S.debit d {t} c := sum_dust ..

lemma variance_sum (c) : S.variance d A c = ∑ t ∈ A, S.variance d {t} c := sum_dust ..

lemma net_sum (c) : S.net d A c = ∑ t ∈ A, S.net d {t} c := by
  simp only [as_net]
  rw [width_sum,debit_sum,← sum_sub_distrib,mul_sum]

lemma cost_sum (g) : S.cost d g A = ∑ t ∈ A, S.cost d g {t} := by
  simp only [cost,size]
  rw [sum_base,sum_dust,sum_add_distrib]

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
