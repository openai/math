module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.CoarseShape
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Perturb
public import OAI.NumberTheory.RankCircuits.Sharp.LP.Solution

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Filter Analytic

/-- Protocol environment over one field. -/
structure Studio (P : Setup F S) (ι : K →+* F) (C : ℝ) : Prop where
  abs : 1 ≤ C
  gates : ∃ D : ℝ, 1 ≤ D ∧ Encoder.Gates P ι C D

namespace Studio
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι : K →+* F} {C : ℝ} (s : Studio P ι C)
include s

theorem reach_coarse :
    ∃ E : ℝ, ∀ᶠ t : ℝ in atTop, ∀ k : Kite, Shape k t →
      exp (t/10) ≤ k.base.L → log k.base.L ≤ t →
      LP.Reach (k.region P ι) (E*t) (exp (-10*t)) := by
  obtain ⟨D,d,g⟩ := s.gates
  obtain ⟨A,a,b,fee⟩ : ∃ A : ℝ, 10000*C ≤ A ∧ 100*(D+rdLog K+20) ≤ A ∧
      2*Plan.premium K C D ≤ A :=
    ⟨max _ (max _ _),le_max_left ..,le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  obtain ⟨E,_,c⟩ := LP.solution.coarse A (by cash only [s.abs,a])
  refine ⟨E,?_⟩
  filter_upwards [c] with t h k shape large small
  refine h _ large _ _ _ k.starting_nonneg
    (k.starting_bound.trans (by cash only [d,b,shape.large]))
    (k.lag_pos d) (shape.lag_bound d b small) (k.seed g.seed d)
    (k.hard g s.abs d a _ (fun u hu => .inr ?_))
  lcash only [a,s.abs,fee,hu,small,shape.large]

theorem coarse : Coarse P ι := by
  obtain ⟨E,r⟩ := s.reach_coarse
  refine ⟨E,?_⟩
  filter_upwards [r,eventually_ge_atTop 10,eventually_ge_atTop (log (dimℚ K))]
    with t h ht deg m dy lo hi
  obtain ⟨k,f,eq,l⟩ := shape ht (by lcash only [lo]) dy
  subst m
  rw [←l] at lo hi
  have small : log k.base.L ≤ t := by lcash only [hi,ht]
  have reach := h k f (by lcash only [lo,ht]) small
  filter_upwards [debit K (exp_pos (-10*t))] with w big
  obtain ⟨u,hu,x,fly,c,e⟩ := Kite.sink reach big (by lcash only [ht])
  refine ⟨(k.wing u).high,x,(f.ends hu).1,(f.ends hu).2,fly.cube,fly.tagged,?_,?_⟩
  · have b : (k.wing u).deficit w x ≤ 3 * exp (-10*t) := by cash only [e]
    apply le_trans _ ((k.wing u).recover_e b)
    rw [k.m,k.L]
    exact sub_le_sub le_rfl (by lcash only [deg,small,ht])
  · simpa only [l] using f.excess x c

theorem calibrate [NumberField.IsTotallyComplex K] :
    Calibrated P ι ∧ PNT.Effective :=
  Destruction.eliminate ι s.coarse

end Studio
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
