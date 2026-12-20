module
public import OAI.NumberTheory.RankCircuits.Place.Basic

public import OAI.NumberTheory.RankCircuits.PF.Menu
public import OAI.NumberTheory.RankCircuits.Aero.Sector

/-! # Inner price -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology NumberField PF

/-- Cold or finite. -/
structure Inner (K L : Type) [Field K] [Field L] where
  σ : K →+* L
  v : AbsoluteValue L ℝ
  k : ℝ
  mode : Mode σ v true k

namespace Inner

variable {S : Scene} {K L : Type} [Field K] [Field L]
variable (d : Inner K L)

def cold (σ : Arch K) : Inner K ℂ := ⟨σ,trivAV ℂ,0,.cold σ⟩
def fin {p} (v : FinEmb K p) : Inner K (Cp p) :=
  ⟨v,NormedField.toAbsoluteValue _,1,.fin v 1 zero_lt_one⟩

lemma k_nn : 0 ≤ d.k := by cases d with | mk _ _ _ h => cases h <;> first | exact le_rfl | exact le_of_lt ‹_›

include d in
lemma algClosed : IsAlgClosed L := by
  cases d with | mk _ _ _ h => cases h <;> infer_instance

lemma ultra : IsNonarchimedean d.v := by
  cases d with | mk _ _ _ h =>
  cases h
  · exact trivAV_ultra _
  · exact fun x y => IsUltrametricDist.norm_add_le_max x y

lemma small (x : 𝓞 K) : d.v (d.σ x) ≤ 1 := by
  cases d with | mk _ _ _ h =>
  cases h
  · rename_i σ
    by_cases h : σ x = 0 <;> simp [trivAV, h]
  · rename_i _ _ v _
    exact finEmb_norm_le_one v x

abbrev State (S : Scene) := PF.State S d.v true d.k
abbrev Rep (S : Scene) := PF.Rep S d.v true d.k

variable (i : d.State S)

lemma kt : 0 ≤ d.k / i.t := div_nonneg d.k_nn (by positivity)

def w := (QPrice.exists_target d.ultra (d.kt i)).choose

lemma w_spec : IsNonarchimedean (d.w i) ∧
    ∀ c, scaleBot (d.k/i.t) (logBot (d.v c)) = logBot (d.w i c) :=
  (QPrice.exists_target d.ultra (d.kt i)).choose_spec

def price := i.price.toPrice (w_spec d i).1 (w_spec d i).2


lemma log_w (x : L) :
    Real.log (d.w i x) = d.k * Real.log (d.v x) / i.t := by
  by_cases hx : x = 0
  · simp [hx]
  have h := (d.w_spec i).2 x
  rw [logBot_of_ne_zero (by simpa),logBot_of_ne_zero (by simpa),scaleBot_coe,
    WithBot.coe_eq_coe] at h
  rw [← h]
  ring

lemma integral (x : 𝓞 K) : d.w i (d.σ x) ≤ 1 := by
  rw [← logBot_le_logBot ((d.w i).nonneg _) zero_le_one, ← (d.w_spec i).2]
  simpa using scaleBot_mono (d.kt i) (logBot_mono (d.v.nonneg _) (d.small x))

abbrev market := sectorMarket (d.price i)

lemma width {s : Finset S.Site} (hs : s.Nonempty) : (d.market i).q.width s = i.price.width s :=
  sector_width _ hs

@[simp] lemma dist_market (p q : S.Site) : (d.market i).q.dist p q = i.price.dist p q := by
  unfold QPrice.dist
  exact d.width i (by simp)
