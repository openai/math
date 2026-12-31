module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PrimeResults
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Leaves
import OAI.NumberTheory.Langlands.LFuncPrimes
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Absolute convergence at the root level

Supplement to Z:analytic: even the individual root terms, counted with multiplicity,
have norm < 1 and are absolutely summable.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

def ScalarAbsoluteTheorem [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ) (w : ℤ) (S : Finset (FinPlace F)),
    ForPartial X w S →
    ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
    (∀ v ∉ S, ∀ a ∈ X.aFrobRoots v, ‖ι a * (v.q : ℂ) ^ (-s)‖ < 1) ∧
      Summable (fun v : {v // v ∉ S} =>
        ((X.aFrobRoots v.val).map (fun a => ‖ι a * (v.val.q : ℂ) ^ (-s)‖)).sum)

theorem scalarAbsolute_of_awayTheorem [PeriodRings] [GeoAPI] [LocalWDData] [AwayTheorem] :
    ScalarAbsoluteTheorem := by
  intro F _ _ p _ X ι w S h s hs
  let σ := s.re - (w : ℝ) / 2
  have hσ : 1 < σ := by unfold σ; linarith only [hs]
  have norm (v) (hv : v ∉ S) (a) (ha : a ∈ X.aFrobRoots v) :
      ‖ι a * (v.q : ℂ) ^ (-s)‖ = (v.q : ℝ) ^ (-σ) := by
    have hx : ‖ι a‖ = (v.q : ℝ) ^ ((w : ℝ) / 2) :=
      ((Frequency.radius h hv a ha).map ι).norm
    rw [norm_mul, hx, Complex.norm_natCast_cpow_of_pos v.q_pos, Complex.neg_re,
      ← Real.rpow_add (Nat.cast_pos.mpr v.q_pos), show -σ = (w : ℝ) / 2 + -s.re by unfold σ; ring]
  constructor
  · intro v hv a ha
    rw [norm v hv a ha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast v.one_lt_q) (by linarith only [hσ])
  · have qsum : Summable (fun v : FinPlace F => (v.q : ℝ) ^ (-σ)) :=
      FinPlace.summable_q_rpow F (neg_lt_neg hσ)
    refine ((qsum.mul_left (X.dim : ℝ)).subtype (· ∉ S)).congr ?_
    rintro ⟨v, hv⟩
    change (X.dim : ℝ) * (v.q : ℝ) ^ (-σ) =
      ((X.aFrobRoots v).map (fun a => ‖ι a * (v.q : ℂ) ^ (-s)‖)).sum
    have hmap : (X.aFrobRoots v).map (fun a => ‖ι a * (v.q : ℂ) ^ (-s)‖) =
        (X.aFrobRoots v).map (fun _ => (v.q : ℝ) ^ (-σ)) :=
      Multiset.map_congr rfl (norm v hv)
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, FRep.aFrobRoots,
      FRep.card_roots, nsmul_eq_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy
