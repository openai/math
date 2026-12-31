module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic
import OAI.NumberTheory.Langlands.Bose.Placements

/-!
# Sensor transformations

These are identities of *panels*, not only represented points, and do
not need any freshness. Start with identities of label taps.
-/

public section

namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open scoped Classical

variable {K E L P Q : Type} [CommSemiring K] [Finite P] [Finite Q]

lemma label_equiv (z : E) (e : P ≃ Q) (f : L → P) :
    label (K := K) z (e ∘ f) = label z f := by
  symm
  unfold label
  apply Sheet.reindex e
  · intro x i j
    simp
  · exact fun _ => rfl
  · intro i
    funext l
    exact if_congr e.injective.eq_iff rfl rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma label_pair (z : E) (f : L → P) (g : L → Q) :
    label (K := K) z (fun x => (f x,g x)) = label z f * label z g := by
  unfold label
  rw [Sheet.mk_mul]
  apply Sheet.reindex (.refl _)
  · intro x i j
    simp [Prod.ext_iff,imp_and]
  · intro i
    simp
  · rintro ⟨i,j⟩
    funext l
    by_cases h : f l = i <;> simp [h]

lemma labels_equiv (s : Finset E) (e : P ≃ Q) (f : L → P) :
    labels (K := K) s (e ∘ f) = labels s f := by simp [labels,label_equiv]

lemma labels_pair (s : Finset E) (f : L → P) (g : L → Q) :
    labels (K := K) s (fun x => (f x,g x)) = labels s f * labels s g := by
  simp [labels,label_pair,Finset.prod_mul_distrib]

end OAI.NumberTheory.Langlands.Bose

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

variable {K : Type} [Field K]

lemma Panel.ext {T : Thermal K} {A} {x y : Panel T A}
    (hd : ∀ b t, x.draw b t = y.draw b t) (hf : x.fund = y.fund) : x = y := by
  cases x; cases y
  exact congrArg₂ _ (funext fun b => funext (hd b)) hf

namespace Thermal

variable (T : Thermal K) {ι κ : Type} [Fintype ι] [Fintype κ]
  (A B : Lab finiteKit)
  (P : Body) (f : ι → ℂ → ℝ) (y : T.Tag → ι → A → K)

lemma map_draw (e : B → A) (b t) :
    ((T.sensor A P f y).draw b t).map (fun v i => v (e i)) =
      labels P.base e * ∏ i, window b P (fun z => P z + f i z) (y t i ∘ e) := by
  let φ : (A → K) →+* (B → K) :=
    { toFun := fun v i => v (e i)
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  change ((T.sensor A P f y).draw b t).map φ = _
  dsimp only [sensor]
  rw [Sheet.map_mul_hom,Sheet.map_prod_hom]
  simp_rw [map_window]
  exact congrArg₂ (· * ·) (labels_precomp P.base id e) rfl

lemma gate_sensor (e : A.Gate B) :
    (T.sensor A P f y).gate e = T.sensor B P f (fun t i => y t i ∘ e.symm) := by
  apply Panel.ext
  · intro b t
    dsimp only [Panel.gate]
    rw [map_draw]
    dsimp only [sensor]
    exact congrArg₂ (· * ·) (labels_equiv P.base e.symm.toEquiv id) rfl
  · dsimp only [Panel.gate,sensor]
    rw [logCard_congr e.toEquiv]

set_option backward.isDefEq.respectTransparency.types false in
lemma prod_sensor (g : κ → ℂ → ℝ) (z : T.Tag → κ → B → K) :
    (T.sensor A P f y).prod (T.sensor B P g z) =
      T.sensor (A.prod B) P (Sum.elim f g)
        (fun t => Sum.elim (fun i => y t i ∘ Prod.fst) (fun i => z t i ∘ Prod.snd)) := by
  apply Panel.ext
  · intro b t
    dsimp only [Panel.prod]
    rw [map_draw,map_draw,mul_mul_mul_comm,← labels_pair]
    dsimp only [sensor]
    rw [Fintype.prod_sum_type]
    rfl
  · have e : logCard (A.prod B) = logCard A + logCard B := logCard_prod A B
    dsimp only [Panel.prod,sensor]
    rw [e,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    ring

lemma sensor_insert (g : κ → ℂ → ℝ) (z : T.Tag → κ → A → K)
    (e : ι → κ) (he : e.Injective)
    (hf : ∀ i, f i = g (e i)) (hy : ∀ t i, y t i = z t (e i))
    (h0 : ∀ j, j ∉ Set.range e → g j = 0) :
    T.sensor A P f y = T.sensor A P g z := by
  apply Panel.ext
  · intro b t
    dsimp only [sensor]
    congr 1
    apply Fintype.prod_of_injective e he
    · intro j hj
      simp [h0 j hj]
    · intro i
      rw [hf,hy]
  · dsimp only [sensor]
    congr 2
    apply Fintype.sum_of_injective e he
    · intro j hj
      simp [h0 j hj]
    · intro i
      rw [hf]

end Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
