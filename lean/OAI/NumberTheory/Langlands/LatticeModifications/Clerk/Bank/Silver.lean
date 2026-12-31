module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Deficit
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bitscope

/-! Reach laws at the physical lens. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Epic.Crate Worth Pane

variable [PrintingKit]

namespace Bank
variable (B : Bank Q paint)

section
variable {a : Client M} {m : ℝ} (z : Fly Q a m)
variable (d : Bool) {f} (hf : e.P.O.Valid f) (K : Worth.Mask S)
include B z hf

lemma reach : Reach (lens Q a d f).M ((lens Q a d f).L K) where
  zero _ _ := lens_zero
  clip _ _ _ h k t := lens_clip B.basic.eagle z.famous hf h k t
  nest {j t T} hj ht le := by
    have x := end_small (d := d) (K := K) B.basic.eagle hf hj ht
    have y := end_small (d := d) (K := K) B.basic.eagle hf hj (ht.trans le)
    suffices cut Q a _ ≤ cut Q a _ by exact this
    rw [← inf_eq_left, ← z.famous.ballad_inf y x, eq_comm]
    apply z.common y (y.sup x)
    filter_upwards [B.go z,B.cone.nest d f hf K hj ht le] with i ok g
    exact g _ ok

omit [PrintingKit] in
lemma expense {j t : ℝ} (hj : 0 ≤ j) (ht : 0 ≤ t) :
    Tendsto (fun i => m * (raw Q a i).gain (e.toll d f) (endpt e d f K j t))
      r.U.f (𝓝 (cost (lens Q a d f).M ((lens Q a d f).L K) j t)) := by
  apply Tendsto.congr (f₂ := _) _ (z.quote (toll_small B.basic.eagle hf)
    (end_small B.basic.eagle hf hj ht))
  intro i
  dsimp only [Epic.Crate.penalty]
  rw [sup_eq_right.mpr]
  · rfl
  intro x
  exact le_add_of_nonneg_right ((link_small hj ht).nonneg _)

omit [PrintingKit] in
lemma profit {j t k T : ℝ} (hj : 0 ≤ j) (ht : 0 ≤ t) (hk : 0 ≤ k) (hT : 0 ≤ T) :
    Tendsto (fun i => m * (raw Q a i).gain (endpt e d f K j t) (endpt e d f K k T))
      r.U.f (𝓝 (cost (lens Q a d f).M ((lens Q a d f).L K) k T -
        cost (lens Q a d f).M ((lens Q a d f).L K) j t)) := by
  refine ((B.expense z d hf K hk hT).sub (B.expense z d hf K hj ht)).congr fun i => ?_
  unfold Custodian.Register.gain; ring

lemma convex (w : Law) :
    DepthConvex (lens Q a d f).M ((lens Q a d f).L K) w := by
  intro j t s hj ht hs
  apply le_of_tendsto_of_tendsto
    (B.profit z d hf K hj.1 ht hj.1 (add_nonneg ht hs))
    (B.profit z d hf K hj.1 (add_nonneg ht hs) hj.1 (add_nonneg (add_nonneg ht hs) hs))
  filter_upwards [B.go z,B.cone.convex d f hf K hj.1 ht hs] with i ok g
  exact mul_le_mul_of_nonneg_left (g _ ok) z.nonneg

lemma silver : Lens (lens Q a d f).M (lens Q a d f).L (mass Ω) where
  mass := mass_add Ω
  nonneg := mass_nonneg Ω
  reach := B.reach z d hf
  bot _ _ hj ht := by
    change cut _ _ (endpt _ _ _ _ _ _) = cut _ _ _
    congr 1
    funext
    simp [endpt,link]
  join j t hj ht K R := by
    classical
    refine Eq.trans ?_ (z.famous.ballad_inf
      (end_small B.basic.eagle hf hj ht)
      (end_small B.basic.eagle hf hj ht))
    apply congrArg (cut Q a)
    funext x
    simp only [endpt,link, inf_sup_left, Jordan.mem_sup, Pi.add_apply, Pi.sup_apply,
      or_and_right, exists_or, ← add_sup]
    congr 1
    have aux (u : ℝ) (p q : Prop) [Decidable p] [Decidable q] [Decidable (p∨q)]
        (hu : 0 ≤ u) : (if p ∨ q then u else 0) = (if p then u else 0) ⊔ (if q then u else 0) := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq,hu]
    apply aux; exact mul_nonneg hj ht

end
end Bank
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
