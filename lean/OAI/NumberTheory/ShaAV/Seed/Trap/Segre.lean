module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Graph
public import OAI.NumberTheory.ShaAV.Metric.Size

/-!
# Two estimates for Segre coordinates

The locally constructed sections of the auxiliary construction form an array
factoring pointwise as a product of coordinate arrays on X up to scalar.
We show

* A lower bound on the minors of two such arrays in terms of their norms and
  chordal distance in *any one* of the factors.
* Norm comparison of any linear combination with its re-expression on primitive
  representatives of the points, by a multilinear polynomial with the same
  coefficients.
-/

@[expose] public section

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {σ : Type} [Fintype σ] {X : PV}

/-- Segre array of a tuple of points, up to scalar. -/
def Segre (X : PV) (x : σ → X) (f : (σ → X.ι) → ℂ) : Prop :=
  ∃ c : ℂ, ∀ i, f i = c * ∏ s, X.coord (x s) (i s)

variable {x y : σ → X} {f g : (σ → X.ι) → ℂ}

namespace Segre

private theorem slice [DecidableEq σ] (hf : Segre X x f) (i : σ → X.ι) (s : σ) :
    ∃ c : ℂ, ∀ j, f (Function.update i s j) = X.coord (x s) j * c := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * ∏ t ∈ Finset.univ.erase s, X.coord (x t) (i t), fun j => ?_⟩
  rw [ha, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self,
    mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl fun t ht => by
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

/-- A minor witnessing projective separation in any factor. -/
theorem wedge (w : World) [Mist.Ultra w.v] (hf : Segre X x f) (hg : Segre X y g)
    (s : σ) :
    ∃ m n, X.chord w (x s) (y s) * w.sup f * w.sup g ≤
      w.v (f m * g n - f n * g m) := by
  classical
  have : Nonempty X.ι := ⟨X.lead (x s)⟩
  obtain ⟨i, hi⟩ := w.exists_eq_sup f
  obtain ⟨k, hk⟩ := w.exists_eq_sup g
  obtain ⟨⟨j, l⟩, hj⟩ := w.exists_eq_sup (fun p : X.ι × X.ι =>
    X.coord (x s) p.1 * X.coord (y s) p.2 - X.coord (x s) p.2 * X.coord (y s) p.1)
  let D := X.coord (x s) j * X.coord (y s) l - X.coord (x s) l * X.coord (y s) j
  change w.v D = w.wedge (X.coord (x s)) (X.coord (y s)) at hj
  obtain ⟨a, ha⟩ := hf.slice k s
  obtain ⟨b, hb⟩ := hg.slice k s
  have peak := hb (k s)
  rw [Function.update_eq_self] at peak
  let minor p := f i * g (Function.update k s p) - f (Function.update k s p) * g i
  by_contra! bad
  have bad' p : w.v (minor p) < X.chord w (x s) (y s) * w.sup f * w.sup g :=
    bad _ _
  have eq : D * f i * b =
      X.coord (x s) j * minor l - X.coord (x s) l * minor j := by
    unfold D minor
    rw [ha, ha, hb, hb]
    ring
  mist only [hi, hk, hj, congrArg w.v peak, congrArg w.v eq, bad' j, bad' l]
    unfold [PV.chord]

/-- Norm of a linear combination via primitive representatives. -/
theorem value [DecidableEq σ] (w : World) (hf : Segre X x f)
    (u : σ → X.ι → ℂ) (hu : ∀ s, Represents X (x s) (u s)) (hn : ∀ s, w.sup (u s) = 1)
    (a : (σ → X.ι) → ℂ) :
    w.v (∑ i, a i * f i) = w.sup f * w.v (∑ i, a i * ∏ s, u s (i s)) := by
  obtain ⟨c, hc⟩ := hf
  choose b hb he using hu
  let d := c / ∏ s, b s
  have factor i : f i = d * ∏ s, u s (i s) := by
    simp only [hc, he, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    exact congrArg (· * _) (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr
      (fun s _ => hb s))).symm
  have ev i : w.v (f i) = w.v d * ∏ s, w.v (u s (i s)) := by
    rw [factor, map_mul, map_prod]
  have sup : w.sup f = w.v d := by
    refine le_antisymm (w.sup_le (w.v.nonneg d) ?_) ?_
    · intro i
      rw [ev]
      exact mul_le_of_le_one_right (w.v.nonneg _) (Finset.prod_le_one₀
        (fun _ _ => w.v.nonneg _) (fun s _ => (w.le_sup (u s) _).trans (hn s).le))
    · have peak (s : σ) : ∃ j, w.v (u s j) = 1 := by
        have : Nonempty X.ι := ⟨X.lead (x s)⟩
        simpa only [hn] using w.exists_eq_sup (u s)
      choose i hi using peak
      simpa only [ev, hi, Finset.prod_const_one, mul_one] using w.le_sup f i
  rw [sup, ← map_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [factor, mul_left_comm])

end Segre
end SAV.Trap
