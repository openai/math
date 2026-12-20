module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Lift
public import OAI.NumberTheory.RankCircuits.DeskTheory.Ray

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

open scoped RealInnerProductSpace Classical

omit [WAPI] in
lemma flank_width (F : Frame S) (n : F.M) (hn : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    gwidth {n+t • F.H,0,n} - gwidth {0,n} ≤ t * (flankFee F n + t / (4*‖n‖)) := by
  have unit : ‖F.H‖ = 1 := by
    have sq : ‖F.H‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans (F.inner_H _)
    nlinarith only [sq,norm_nonneg F.H]
  have step : ‖t • F.H‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg ht,unit,mul_one]
  rw [Gaussian.width_triangle, Gaussian.perim3, Gaussian.width_pair, dist_zero_right,
    dist_zero_left, dist_comm n, dist_eq_norm, add_sub_cancel_left, step, flankFee]
  have e := norm_add_sq_real n (t • F.H)
  rw [step,real_inner_smul_right,real_inner_comm,F.inner_H] at e
  have p : 0 < ‖n‖ := norm_pos_iff.mpr hn
  field_simp
  nlinarith only [e,sq_nonneg (‖n+t • F.H‖-‖n‖)]

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

namespace Reel

omit [WAPI] in
lemma Ready.flank (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    x.loss (record (F.site n) f) ≤ flankFee F n * rangeLog f := by
  let T : Config S K α := record (F.site n) f
  let fee (t : ℝ) := (flankFee F n + t / (4*‖n‖)) * rangeLog f
  have cont : Continuous fee := by unfold fee; fun_prop
  rw [show flankFee F n * rangeLog f = fee 0 by simp [fee]]
  apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have held : ∀ᶠ s in horizon, ∀ q ∈ ({0,n} : Finset _),
      (x.trial T s).cfg.Holds (F.site q) (f ∘ x.port) := by
    filter_upwards [eventually_ge 0] with s hs
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    rw [show F.site 0 = 0 by exact F.apt.site_zero]
    exact ⟨((hx.ported hs).comp f).add,(holds_record.pull x.port).add_left⟩
  have l := hx.copy_bound (T := T) good_record F f _ (Finset.insert_nonempty ..)
    held (n+t • F.H)
  have lower := hx.slope (T := record (F.site n) f) good_record t
  rw [shift_record] at lower
  rw [show F.site (n+t • F.H) = Scene.shift t (F.site n) by exact F.apt.site_shift ..] at l
  apply (mul_le_mul_iff_right₀ ht).mp
  unfold fee
  rw [← mul_assoc t _ (rangeLog f)]
  apply (add_le_add_iff_left (x.price .cold T)).mp
  have := hx.finite
  have : Nonempty α := Nonempty.map x.port inferInstance
  have nn : 0 ≤ rangeLog f :=
    Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := Set.range f)))
  exact lower.trans (l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (flank_width F n hn ht.le) nn)))

end Reel

namespace Estate

variable (E : Estate k)
include E

lemma flank_reel (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    ∃ y, Flank (k.desk hx) F n f y := by
  have hT : (record (K := K) (F.site n) f).Good := good_record
  refine ⟨k.desk (hx.upgrade hT), ?_⟩
  constructor
  · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · intro t
    exact hx.flank_liquid (F.site n) f (fun w => good_manifest S K (t w))
  · intro v U i bd e g
    apply (E.intermediate hx.toStock hT v).zero F U i bd (g ∘ f)
    refine Sees.proj_zero ((hx.attach hT).watches (E.arena v)) i (far_ray n e ?_) g
    intro t _
    filter_upwards [Clock.eventually_now t] with s hs
    refine ⟨s.now,hs,?_⟩
    rw [Scene.shift_zero]
    simp only [Reel.bare,Reel.attach_cfg,scale_record,pull_record]
    exact holds_record.add_left
  · rw [desk_e,desk_e]
    exact hx.flank F n hn f

lemma flank (d : Desk k.setup α) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    ∃ y, Flank d F n f y :=
  E.flank_reel (st d).ready F n hn f

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
