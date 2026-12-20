module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Prize
public import OAI.NumberTheory.RankCircuits.DeskTheory.Ink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

omit [WAPI] in
lemma arch_count : wt K * Fintype.card (Arch K) = 1 := by
  simp [wt, Arch, NumberField.Embeddings.card, Module.finrank_pos.ne']

namespace Estate

variable (E : Estate k) [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
include E

lemma reward (hx : x.Ready) (b : Band) (f : α → 𝓞 K) (r : ℝ)
    (h : Reward (k.desk hx) b f v r) :
    (x.upgrade (mask b f 0 1)).price (.fin v) 0 + r * x.loss (mask b f 0 1) ≤
      x.price (.fin v) 0 := by
  rcases h with rfl|⟨pos,j,hj,F,h⟩
  · rw [zero_mul,add_zero]
    exact hx.upgrade_na .fin (by simp) good_zero
  exact hx.reward_pos b f (E.watch hx v) hj pos F (by
    simpa [radialNorm, World.N,zone,Model.Symbol.eval] using h)

variable [IsGalois ℚ K]

lemma step_reel (hx : x.Ready) (b : Band) (f : α → 𝓞 K) :
    ∃ y, SensorStep (k.desk hx) b f y := by
  have hT : (mask (S := S) b f 0 1).Good := by simp
  refine ⟨k.desk (hx.upgrade hT), ?_⟩
  constructor
  · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · exact E.plant hx.toStock hT (by simp [mask]) (shutter_zero b)
  · rw [desk_e,desk_e]
    exact hx.mask_loss (E.arena Classical.ofNonempty) b f
  · intro h d hh hw hd s r hr
    rw [desk_e,desk_e,desk_ht,desk_ht]
    have pay := hx.liquid_rebate (hx.upgrade hT) (t := 0) (u := 0)
      (fun _ => hx.upgrade_na .fin hT good_zero) s (fun v => r v * x.loss (mask b f 0 1))
      (fun _ => _)
      (fun v m => E.reward hx b f _ (hr v m))
      (fun σ => hx.arch_discount b f σ hh hw hd)
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
      ← mul_assoc (wt K) (Fintype.card (Arch K):ℝ), arch_count,
      ← Finset.sum_mul, Reel.Ready.liquid_zero, Reel.Ready.liquid_zero] at pay
    unfold Reel.loss at pay
    linarith only [pay, hx.upgrade_cap hT]

theorem sensors : Sensors k.setup where
  cap x v b f := by
    have := E.grading
    have := E.probing
    exact SpreadCap.ceiling x v b f
  marker _ _ _ := E.marker
  sensor x := E.step_reel (st x).ready

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
