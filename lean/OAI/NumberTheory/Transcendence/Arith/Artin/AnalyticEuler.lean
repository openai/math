module

public import OAI.NumberTheory.Transcendence.Arith.Artin.EulerDen

/-!
# Euler product propagation

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter
open scoped Classical
namespace Artin.Euler

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

def factors (s : ℂ) (v : FinPlace K) : ℂ :=
  if v ∈ S then 1 else (A.eulerDen v s)⁻¹

lemma isMultiplicative_factors (s : ℂ) :
    IsMultiplicative (fun A => factors A S s) where
  base := by
    funext v
    rw [factors,(isMultiplicative_eulerDen v s).base]
    simp
  congr h := by
    funext v
    rw [factors,factors,(isMultiplicative_eulerDen v s).congr h]
  prod A B := by
    funext v
    rw [Pi.mul_apply,factors,factors,factors,(isMultiplicative_eulerDen v s).prod]
    split <;> simp [mul_comm]

lemma factors_ne {s : ℂ} (hs : 1 < s.re) (v : FinPlace K) :
    factors A S s v ≠ 0 := by
  rw [factors]
  split
  · exact one_ne_zero
  · exact inv_ne_zero (eulerDen_ne A v s ((lt_trans zero_lt_one hs).ne'))

lemma factors_ind (e : K ≤ L) (V : Artin qbar (GK L)) (s : ℂ) (v : FinPlace K) :
    factors (V.ind e) S s v =
      ∏ w ∈ above e v, factors V (overPlaces (inc e) S) s w := by
  rw [factors, eulerDen_ind]
  split
  · symm
    exact Finset.prod_eq_one (fun w hw => by
      rw [factors,ite_eq_left (by rwa [mem_overPlaces, (mem_above ..).mp hw])])
  · rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w hw => by
      rw [factors,ite_eq_right (by rwa [mem_overPlaces, (mem_above ..).mp hw])]

lemma factors_hasProd_ind (e : K ≤ L) (V : Artin qbar (GK L)) (s x : ℂ)
    (h : HasProd (factors V (overPlaces (inc e) S) s) x) :
    HasProd (factors (V.ind e) S s) x := by
  have ht : Tendsto (overPlaces (inc e)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro T
    refine ⟨T.image (FinPlace.comap (inc e)),?_⟩
    intro T' h' w hw
    exact mem_overPlaces.mpr (h' (Finset.mem_image_of_mem _ hw))
  refine Tendsto.congr' ?_ (h.comp ht)
  refine Eventually.of_forall fun T => ?_
  rw [Function.comp_apply]
  simp_rw [factors_ind]
  rw [← Finset.prod_biUnion]
  · apply Finset.prod_congr _ (by intros; rfl)
    ext w; simp
  · intro v _ u _ hne
    exact Finset.disjoint_left.mpr fun w hw hw' =>
      hne (((mem_above ..).mp hw).symm.trans ((mem_above ..).mp hw'))

variable {A B S} {s x y : ℂ}

lemma hasProd_prod (ha : HasProd (factors A S s) x) (hb : HasProd (factors B S s) y) :
    HasProd (factors (A.prod B) S s) (x*y) := by
  rw [(isMultiplicative_factors S s).prod]
  exact ha.mul hb

lemma hasProd_of_prod (ha : HasProd (factors A S s) x) (hx : x ≠ 0)
    (hb : HasProd (factors (A.prod B) S s) y) :
    HasProd (factors B S s) (y / x) := by
  rw [(isMultiplicative_factors S s).prod] at hb
  refine Tendsto.congr' ?_ (Tendsto.div hb ha hx)
  filter_upwards [ha.eventually_ne hx] with T ht
  simp only [Pi.div_apply, Pi.mul_apply, Finset.prod_mul_distrib]
  exact mul_div_cancel_left₀ _ ht

end Artin.Euler

end OAI.NumberTheory.Transcendence
