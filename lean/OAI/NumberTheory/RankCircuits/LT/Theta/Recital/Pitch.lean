module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Swap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}


namespace Theta

@[no_expose] def pitch (f : Ade L → ℂ) (a : L) :=
  holoMean L (fun x => Ade.ψ (Ade.diag a * x) * leaf f x)

lemma pitch_def (f : Ade L → ℂ) (a : L) :
    pitch f a = holoMean L (fun x => Ade.ψ (Ade.diag a * x) * leaf f x) := by rfl

namespace Print

variable {f g : Ade L → ℂ}

lemma pitch_sub (hf : Print f) (hg : Print g) (a : L) :
    pitch (fun x => f x - g x) a = pitch f a - pitch g a := by
  unfold pitch
  rw [← Amp.eval_sub]
  · congr 1; funext x
    rw [leaf, (hf.summable x).tsum_sub (hg.summable x),mul_sub]
    rfl
  · exact (Ade.continuous_ψ.comp (by fun_prop)).mul hf.continuous
  · exact (Ade.continuous_ψ.comp (by fun_prop)).mul hg.continuous

lemma pitch_const_mul (hf : Print f) (c : ℂ) (a : L) :
    pitch (fun x => c * f x) a = c * pitch f a := by
  unfold pitch
  rw [← Amp.eval_left]
  · congr 1; funext x
    rw [leaf,tsum_mul_left,mul_left_comm]; rfl
  · exact (Ade.continuous_ψ.comp (by fun_prop)).mul hf.continuous

lemma leaf_eq (hf : Print f) (hg : Print g) (e : ∀ a, pitch f a = pitch g a) :
    leaf f = leaf g :=
  holo_eq_of_coeff hf.continuous (leaf_periodic _) hg.continuous (leaf_periodic _) e

open MeasureTheory
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y} {j : Y → ℂ}
  [AddCommGroup Y] [IsTopologicalAddGroup Y]
  [LocallyCompactSpace Y] [T2Space Y] [Measure.IsAddHaarMeasure μ]

lemma mute_pitch (hf : Print f) (a : L)
    (τ : Y →+ Ade L) (ct : Continuous τ) {z : Ade L → Y} (cz : Continuous z)
    (shift : ∀ x y, z (x + τ y) = z x + y)
    (cj : Continuous j) (i : Integrable j μ)
    (zero : (∫ y, Ade.ψ (Ade.diag a * τ y) * j y ∂μ) = 0)
    (fac : ∀ x, ∃ c : ℂ, ∀ y, f (x + τ y) = c * j (z x + y)) :
    pitch f a = 0 := by
  let F x := Ade.ψ (Ade.diag a * x) * f x
  have e : pitch f a = holoMean L (leaf F) := by
    rw [pitch_def]
    congr 1; funext x
    rw [leaf,← tsum_mul_left,leaf]
    refine tsum_congr fun b => ?_
    unfold F
    rw [mul_add,AddChar.map_add_eq_mul,← map_mul Ade.diag,Ade.ψ_diag,mul_one]
  rw [e]
  have c : Continuous (fun x => Ade.ψ (Ade.diag a * x)) :=
    Ade.continuous_ψ.comp (continuous_const.mul continuous_id')
  have p : Print F := hf.mono (c.mul hf.cont) (by simp [F,Ade.norm_ψ])
  refine p.mute τ ct cz shift ((c.comp ct).mul cj) ?_ zero (fun x => ?_)
  · exact i.mono (((c.comp ct).mul cj).aestronglyMeasurable)
      (.of_forall (fun y => by simp [Ade.norm_ψ]))
  obtain ⟨d,h⟩ := fac x
  refine ⟨Ade.ψ (Ade.diag a * (x - τ (z x))) * d, fun y => ?_⟩
  change Ade.ψ _ * f _ = _ * (Ade.ψ (Ade.diag a * τ (z x + y)) * _)
  rw [h, mul_mul_mul_comm _ d, ← AddChar.map_add_eq_mul, ← mul_add,map_add τ,
      ← add_assoc,sub_add_cancel]

end Print
end Theta
end OAI.NumberTheory.RankCircuits.LT
