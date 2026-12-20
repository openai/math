module

public import OAI.NumberTheory.RankCircuits.Aero.Cloud
public import OAI.NumberTheory.RankCircuits.Aero.Chipped

/-! # Configurations priced from a PF formula -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace AeroCost

open PF
variable [NumberField K] (F : Formula S K) (σ : Arch K)
  [Finite α] [Nonempty α] {x y z : Config S K α}

def cost : Flavor K → Config S K α → ℝ
| .cold => cold F
| .fin v => hot F v
| .arch σ => warm F σ


lemma pair (v : Flavor K) {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost F v (record p (@id α) + record q id) = d * Real.log (Nat.card α) := by
  cases v <;> simp only [cost,cold,hot]
  case' arch => rw [warm_plain F _ valid_id.record (by simp),cold]
  all_goals exact Inner.toll_pair _ _ h


lemma diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : Flavor K) (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost F v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α) := by
  have h : (∑ p ∈ s, record (K:=K) (a.site p) (@id α)).Valid := by
    obtain ⟨p,hp⟩ := hs
    rw [← Finset.add_sum_erase _ _ hp]
    exact valid_id.add (by simp)
  cases v <;> simp only [cost,cold,hot]
  case' arch => rw [warm_plain F _ h (by simp),cold]
  all_goals exact Inner.toll_diag _ _ _ hs

def costs : Config.Costs S K where
  cost := cost F
  nonneg v _ hx := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_nn _ _ hx
    all_goals exact Inner.toll_nonneg _ _ hx
  prod v _ _ hx hy := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_prod _ _ hx hy
    all_goals exact Inner.toll_prod _ _ hx hy
  pull v _ hx e := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_pull _ _ hx e
    all_goals exact Inner.toll_pull _ _ e _
  mono v _ _ hx hy := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_mono _ _ hx hy
    all_goals exact Inner.toll_mono _ _ hx hy
  free v _ hx _ _ _ h := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_free _ _ hx h
    all_goals exact Inner.toll_free _ _ h
  shift v _ hx c := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_shift _ _ hx c
    all_goals exact Inner.toll_shift _ _ hx c
  convex v _ _ _ hx hy _ ht hz := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_convex _ _ hx hy ht hz
    all_goals exact Inner.toll_convex _ ht _ hx hy hz
  move v _ _ _ _ h _ _ hx := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_move _ _ h hx
    all_goals exact Inner.toll_move _ _ h hx
  pair v _ _ _ _ _ _ h := pair F v h
  diag v _ _ _ a _ hs := diag F v a hs
  copy hv _ hx a _ _ hs hr _ _ h := by
    cases hv <;> simp only [cost,cold,hot] <;> exact Inner.toll_copy _ _ a hx hs hr h
  held_sensor hv _ _ _ hz h := by
    cases hv <;> simp only [cost,cold,hot] <;> exact Inner.toll_held _ _ hz h
  mask_zero hv _ hx b f c := by
    cases hv <;> simp only [cost,cold,hot] <;> exact Inner.toll_mask_zero _ _ hx b f c
  fees := standard.fees
  scale hx _ ht := cold_scale F hx ht
  fin_le hx v := hot_le F v hx
  arch_le hx σ := warm_le F σ hx
  pf hx s := product_formula F hx s
  arch_held hx _ hz h _ _ hB hb := warm_held F _ hx hz h hB hb
  cert hd c _ hε := warm_cert F _ hd c hε


end AeroCost
end OAI.NumberTheory.RankCircuits.Aero

namespace OAI.NumberTheory.RankCircuits

/-- Export. -/
theorem Config.exists_costs {S : Scene} {K : Type} [Field K] [NumberField K]
    (F : PF.Formula S K) :
    ∃ C : Config.Costs S K, ∀ {p} (v : FinEmb K p), Chip.Agree C v :=
  ⟨Aero.AeroCost.costs F,
    fun {_} v => Aero.Inner.agree _ v (F.hot ⟨_,v⟩) (fun _ _ => rfl)⟩
