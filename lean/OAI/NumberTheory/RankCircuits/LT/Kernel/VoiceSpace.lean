module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Swing
public import Mathlib.MeasureTheory.Function.L2Space

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped InnerProductSpace

structure Audible (s : ℝ) (f : G → ℂ) : Prop where
  cont : Continuous f
  periodic : Periodic s f
  bound : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M

variable (K)

@[expose] def voices (s : ℝ) : Submodule ℂ (G → ℂ) where
  carrier := {f | Audible s f}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, 0, by simp⟩
  add_mem' := by
    rintro f g ⟨cf,pf,M,bf⟩ ⟨cg,pg,N,bg⟩
    exact ⟨cf.add cg, fun γ x => congrArg₂ (· + ·) (pf γ x) (pg γ x),
      M+N, fun x => (norm_add_le ..).trans (add_le_add (bf x) (bg x))⟩
  smul_mem' := by
    rintro c f ⟨cf,pf,M,bf⟩
    exact ⟨continuous_const.smul cf, fun γ x => congrArg (c • ·) (pf γ x),
      ‖c‖*M, fun x => (norm_smul_le c (f x)).trans
        (mul_le_mul_of_nonneg_left (bf x) (norm_nonneg _))⟩

abbrev Ear (s : ℝ) := ↥(Lp ℂ 2 (room K s))

variable {K}

lemma audible (f : voices K s) : Audible s f.val := f.property

lemma Audible.act {f : G → ℂ} (h : Audible s f) (A : Amp G) :
    Audible s (A.act f) := by
  obtain ⟨M,hM⟩ := h.bound
  obtain ⟨N,S,-,b⟩ := A.bounded
  refine ⟨A.continuous_act h.cont, fun γ x => ?_, N*M, fun x => ?_⟩
  · refine congrArg A (funext (fun g => ?_))
    rw [mul_assoc, h.periodic]
  · exact b.le (h.cont.comp (continuous_const.mul continuous_id))
      ((norm_nonneg _).trans (hM 1)) (fun _ _ => hM _)

def sound (s : ℝ) : Amp G →* Module.End ℂ (voices K s) where
  toFun A := {
    toFun := fun f => ⟨_, (audible f).act A⟩
    map_add' := fun f g => Subtype.ext (A.act_add (audible f).cont (audible g).cont)
    map_smul' := fun c f => Subtype.ext (A.act_smul c (audible f).cont)
  }
  map_one' := LinearMap.ext fun f => Subtype.ext (Amp.one_act (audible f).cont)
  map_mul' A B := LinearMap.ext fun f => Subtype.ext (A.mul_act B (audible f).cont)

lemma sound_val (A : Amp G) (f : voices K s) :
    (sound s A f).val = A.act f.val := by simp [sound]

attribute [local instance] room_light room_open

variable [Fact (0 < s)]

private lemma lp (f : voices K s) : MemLp f.val 2 (room K s) := by
  obtain ⟨M,h⟩ := (audible f).bound
  exact MemLp.of_bound (audible f).cont.aestronglyMeasurable M (Eventually.of_forall h)

/-- L² embedding of bounded continuous periodic functions. -/
def mic : voices K s →ₗ[ℂ] Ear K s where
  toFun f := (lp f).toLp _
  map_add' f g := (lp f).toLp_add (lp g)
  map_smul' c f := (lp f).toLp_const_smul c

lemma mic_val (f : voices K s) : mic f =ᵐ[room K s] f.val :=
  (lp f).coeFn_toLp

lemma mic_inj : Function.Injective (mic (K := K) (s := s)) :=
  fun f g e => Subtype.ext
    (((audible f).cont.ae_eq_iff_eq (room K s) (audible g).cont).mp
      (((lp f).toLp_eq_toLp_iff (lp g)).mp e))

lemma mic_inner (f g : voices K s) :
    ⟪mic f, mic g⟫_ℂ = ∫ x, star (f.val x) * g.val x ∂room K s := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mic_val f, mic_val g] with x ef eg
  rw [ef,eg]
  simp [mul_comm]

lemma sound_adjoint (A : Amp G) (f g : voices K s) :
    ⟪mic f, mic (sound s A g)⟫_ℂ = ⟪mic (sound s (star A) f), mic g⟫_ℂ := by
  obtain ⟨cf,pf,M,bf⟩ := audible f
  obtain ⟨cg,pg,N,bg⟩ := audible g
  let F (x y : G) := star (f.val y) * g.val x
  have b : ∃ b : ℝ, ∀ x y, ‖F x y‖ ≤ b := by
    refine ⟨M*N, fun x y => ?_⟩
    unfold F
    rw [norm_mul, norm_star]
    exact mul_le_mul (bf y) (bg x) (norm_nonneg _) ((norm_nonneg _).trans (bf y))
  have e x : star (f.val x) * (sound s A g).val x = A (fun k => F (x*k) x) := by
    rw [sound_val]
    exact (A.eval_left _ (cg.comp (continuous_const.mul continuous_id))).symm
  rw [mic_inner,mic_inner]
  simp_rw [e]
  rw [swing (s := s) F ((cf.comp continuous_snd).star.mul (cg.comp continuous_fst))
    (fun γ x y => by unfold F; rw [pf,pg]) b A]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [sound_val, Amp.act_eq, A.star_apply (by fun_prop), star_star]
  exact A.eval_right _ (cf.comp (continuous_const.mul continuous_id.inv)).star

end OAI.NumberTheory.RankCircuits.LT.Kernel
