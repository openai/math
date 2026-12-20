module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.RankCircuits.DeskTheory.ReelProduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}


/-- Weighted sum of hot-cold discrepancies over archimedean places and
the indicated finite places. -/
def flux (P : Flavor K → ℝ) (s : Finset (FinPlace K)) :=
  wt K * ((∑ σ, (P (.arch σ) - P .cold)) + ∑ v ∈ s, (P (.fin v) - P .cold))

lemma weight_nonneg : 0 ≤ wt K := by unfold wt; positivity

lemma flux_add (P Q : Flavor K → ℝ) (s : Finset (FinPlace K)) :
    flux (P+Q) s = flux P s + flux Q s := by
  simp only [flux, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]
  ring

lemma flux_sub_const (P : Flavor K → ℝ) (b : ℝ) (s : Finset (FinPlace K)) :
    flux (fun v => P v - b) s = flux P s := by simp [flux]

lemma tendsto_flux {I : Type*} {l : Filter I} {P : I → Flavor K → ℝ} {Q : Flavor K → ℝ}
    (h : ∀ v, Tendsto (fun i => P i v) l (𝓝 (Q v))) (s : Finset (FinPlace K)) :
    Tendsto (fun i => flux (P i) s) l (𝓝 (flux Q s)) := by
  unfold flux
  exact tendsto_const_nhds.mul
    ((tendsto_finsetSum _ fun _ _ => (h _).sub (h _)).add
      (tendsto_finsetSum _ fun _ _ => (h _).sub (h _)))

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

def profile (x : Reel C Ω α) (T : Config S K α) (v : Flavor K) := x.price v T

/-- PF potential. -/
def pot (x : Reel C Ω α) (T : Config S K α) :=
  ⨅ s, flux (x.profile T) s

/-- Ceiling for credit. -/
def budget (x : Reel C Ω α) :=
  ⨅ T : {T : Config S K α // T.Good}, x.pot T

lemma le_pot {a : ℝ} (h : ∀ s, a ≤ flux (x.profile T) s) : a ≤ x.pot T :=
  le_ciInf h

lemma le_budget {a : ℝ} (h : ∀ T : Config S K α, T.Good → a ≤ x.pot T) : a ≤ x.budget := by
  have : Nonempty {T : Config S K α // T.Good} := ⟨⟨0,good_zero⟩⟩
  exact le_ciInf fun T => h T.1 T.2

lemma pot_congr {U : Config S K β}
    (h : ∀ v, x.price v T = y.price v U) : x.pot T = y.pot U := by
  have : x.profile T = y.profile U := funext h
  unfold pot; rw [this]

namespace Roll
variable (hx : x.Roll)
include hx

lemma flux_nonneg (hT : T.Good) (s) : 0 ≤ flux (x.profile T) s := by
  apply mul_nonneg weight_nonneg
  rw [← neg_le_iff_add_nonneg, ← Finset.sum_neg_distrib]
  simpa only [profile, neg_sub] using hx.pf hT s

lemma flux_bdd (hT : T.Good) : BddBelow (Set.range (flux (x.profile T))) :=
  ⟨0, by rintro _ ⟨s,rfl⟩; exact hx.flux_nonneg hT s⟩

lemma pot_le (hT : T.Good) (s) : x.pot T ≤ flux (x.profile T) s := ciInf_le (hx.flux_bdd hT) s

lemma tendsto_pot (hT : T.Good) : Tendsto (flux (x.profile T)) atTop (𝓝 (x.pot T)) := by
  refine tendsto_atTop_ciInf ?_ (hx.flux_bdd hT)
  intro s t st
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  refine add_le_add le_rfl ?_
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg st
    fun v _ _ => neg_nonneg.mpr (sub_nonpos.mpr (hx.fin_le v hT))

lemma pot_nonneg (hT : T.Good) : 0 ≤ x.pot T := le_pot (hx.flux_nonneg hT)

lemma budget_nonneg : 0 ≤ x.budget := le_budget (fun _ => hx.pot_nonneg)

lemma budget_le (hT : T.Good) : x.budget ≤ x.pot T := by
  unfold budget
  refine ciInf_le (f := fun t : {t : Config S K α // t.Good} => x.pot t) ?_ ⟨T,hT⟩
  exact ⟨0, by rintro _ ⟨⟨_,h⟩,rfl⟩; exact hx.pot_nonneg h⟩

lemma pot_prod (hy : y.Roll) : (x.prod y).pot 0 = x.pot 0 + y.pot 0 := by
  have h : (x.prod y).profile 0 = x.profile 0 + y.profile 0 := funext (hx.base_prod hy)
  have a := (hx.prod hy).tendsto_pot good_zero
  rw [h] at a
  refine tendsto_nhds_unique a ?_
  rw [show flux (x.profile 0 + y.profile 0) = flux (x.profile 0) + flux (y.profile 0)
    from funext (flux_add _ _)]
  exact (hx.tendsto_pot good_zero).add (hy.tendsto_pot good_zero)

end Roll

lemma Iso.budget_le {e E} (i : x.Iso y e E) (hy : y.Roll) : x.budget ≤ y.budget := by
  refine le_budget fun T hT => ?_
  exact ((i.roll hy).budget_le ((good_pull e).mpr hT)).trans
    (pot_congr (fun v => i.price hy v hT)).le

lemma Iso.budget {e E} (i : x.Iso y e E) (hy : y.Roll) : x.budget = y.budget :=
  le_antisymm (i.budget_le hy) (i.symm.budget_le (i.roll hy))

lemma Iso.pot {e E} (i : x.Iso y e E) (hy : y.Roll) : x.pot 0 = y.pot 0 :=
  pot_congr (fun v => by simpa using i.price hy v good_zero)

lemma flux_mono {P Q : Flavor K → ℝ}
    (h : ∀ v, P v - P .cold ≤ Q v - Q .cold) (s) : flux P s ≤ flux Q s :=
  mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun _ _ => h _)
    (Finset.sum_le_sum fun _ _ => h _)) weight_nonneg

lemma Roll.pot_mono (hx : x.Roll) (hT : T.Good) {U : Config S K β}
    (h : ∀ v, x.price v T - x.price .cold T ≤ y.price v U - y.price .cold U) :
    x.pot T ≤ y.pot U :=
  le_pot (fun s => (hx.pot_le hT s).trans (flux_mono h s))

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
