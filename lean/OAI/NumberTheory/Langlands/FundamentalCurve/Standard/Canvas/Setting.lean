module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Theatre.Lane
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Listening
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Curtain

/-!
# The calibrated harmonic comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory Sites Forms Via Global _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape

variable {k : Type} [Field k] [Points k] {C : Canvas k}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

section Change
omit [Points k]
variable {H' : Type} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  {p : C.G.Z → H →L[ℂ] H} {q : C.G.Z → H' →L[ℂ] H'}
  (e : H ≃ₗᵢ[ℂ] H') {ι : Type} [Fintype ι] [DecidableEq ι]
  (h : ∀ z x, e (p z x) = q z (e x)) {i : Timed}

abbrev tracks (e : H ≃ₗᵢ[ℂ] H') :=
  lines (ι := ι) e.toContinuousLinearEquiv.toContinuousLinearMap

include h

omit [Fintype ι] [DecidableEq ι] in
theorem rotate_lines (z) (x : Col ι H) :
    tracks e (lines (p z) x) = lines (q z) (tracks e x) :=
  PiLp.ext fun _ => h ..

theorem rotate_mem {ρ : C.Co i ι} {x} (hx : x ∈ Tones p ρ) : tracks e x ∈ Tones q ρ :=
  fun g => by rw [← rotate_lines e h,hx g, lines_mix]

def rotateTones (h : ∀ z x, e (p z x) = q z (e x)) (ρ : C.Co i ι) :
    Tones p ρ ≃L[ℂ] Tones q ρ where
  toFun x := ⟨_, rotate_mem e h x.property⟩
  invFun x := ⟨_, rotate_mem e.symm (by
    intro _ _; apply e.injective; rw [h,e.apply_symm_apply,e.apply_symm_apply]) x.property⟩
  left_inv x := Subtype.ext (PiLp.ext fun _ => e.symm_apply_apply _)
  right_inv x := Subtype.ext (PiLp.ext fun _ => e.apply_symm_apply _)
  map_add' x y := Subtype.ext ((tracks e).map_add ..)
  map_smul' z x := Subtype.ext ((tracks e).map_smul ..)
  continuous_toFun := continuous_induced_rng.mpr ((tracks e).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr ((tracks e.symm).continuous.comp continuous_subtype_val)

def Audition.adjust {U : C.Scorebook} {L : C.Card} (D : Audition U L p)
    (h : ∀ z x, e (p z x) = q z (e x)) : Audition U L q where
  forms ρ := (D.forms ρ).trans (rotateTones e h ρ).toLinearEquiv
  small {i ι _ _ ρ} x := by
    rw [D.small]
    have h := (rotateTones e h ρ).toHomeomorph.isEmbedding.tendsto_nhds_iff
      (f := fun n => D.forms ρ (x n)) (l := Filter.atTop) (y := 0)
    rw [ContinuousLinearEquiv.coe_toHomeomorph,map_zero] at h
    exact tendsto_subtype_rng.symm.trans (h.trans tendsto_subtype_rng)
  via_rule r x := by
    change tracks e (D.forms _ _).val = _
    rw [D.via_rule,lines_mix]; rfl
  pull_rule f r x := by
    change tracks e (D.forms _ _).val = _
    rw [D.pull_rule,rotate_lines e h]; rfl


def Audition.Unmasked.adjust {U : C.Scorebook} {L : C.Card} {D : Audition U L p} (E : D.Unmasked)
    (h : ∀ z x, e (p z x) = q z (e x)) : (D.adjust e h).Unmasked where
  solo hi := e.symm.toLinearEquiv.trans (E.solo hi)
  converges hi x y := (E.converges hi (fun n => e.symm (x n)) (e.symm y)).trans
    (e.symm.toHomeomorph.isEmbedding.tendsto_nhds_iff).symm
  movement hi hj f x := by
    refine (E.movement hi hj f (e.symm x)).trans (congrArg (E.solo hi) ?_)
    apply e.injective
    rw [h,e.apply_symm_apply]
    exact (e.apply_symm_apply _).symm
  pull hi _ _ _ ρ x j X := by
    rw [E.pull hi]
    change _ = (E.solo hi (e.symm (e _))).app X
    rw [e.symm_apply_apply]
    rfl

end Change
abbrev leftDesk (C : Canvas k) (d : Deco (C.pit left)) : Desk k :=
  ⟨C.Wire, C.pool, _, _, C.Y, C.pose 1, _, _, C.D.sc, d⟩

variable [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]
  [C.high.HasSt C.d]

local instance left_st (d : Deco (C.pit left)) :
    (C.leftDesk d).meter.HasSt (C.leftDesk d).D :=
  inferInstanceAs (C.high.HasSt C.d)

/-- Calibration of unary chart sections by the stable log. -/
def Tuned (F : Deco.Family C.Solo) (γ : H → Γₘ F.O) (e : C.Height ≃ₗᵢ[ℂ] H) : Prop :=
  let d : Deco (C.pit left) := F.dec C.spotlight
  let X := C.leftDesk d
  ∀ [X.Working], X.Equipped → X.Features →
    ∀ h : ScalarRecovers X.move X.proj,
      ∀ x, (γ (e x)).app C.spotlight = Desk.Recover.log h x
theorem setting
    [C.D.sc.HasStPull] [Pinching k] [Recovery]
    {Z : C.Zones} {U : C.Scorebook} {b : C.Baton}
    (a : C.Amplifies) (h : Z.Placed U)
    (dense : LeftDense C) (l : Listens Z b.lab)
    (e : C.Height ≃ₗᵢ[ℂ] H) {p : C.G.Z → H →L[ℂ] H}
    (g : ∀ z x, e (C.D.sc.stPull z x) = p z (e x)) :
    ∃ D : Audition U b.phases.card p, ∃ E : D.Unmasked, ∀ (F : Deco.Family C.Solo) (γ : H → Γₘ F.O),
      opening U = F → Tuned F γ e → E.Pinned γ := by
  have := lights Z U h
  have t := active Z U a h
  have s := sounded Z U a h dense
  have r : (tune Z U a).Performance b :=
    ⟨t,s,supply Z U a h,(hears U a b h l).repertoire t s⟩
  let D := Theatre.concert r
  refine ⟨D.adjust e g,(Theatre.reveal r).adjust e g, ?_⟩
  rintro _ γ rfl plays
  let d : Deco (C.pit left) := (opening U).dec C.spotlight
  let X := C.leftDesk d
  have : X.Working := lights Z U h left
  have eq : X.Equipped := h.equipped left
  have recovers := X.scalar_recovers eq C.unary.strict dense
  refine ⟨rfl, fun x => heq_of_eq (backstage_ext ?_)⟩
  have n := (Theatre.act_note r (show Bare left from trivial) (e.symm x)).choose_spec
  have z := plays eq eq.features recovers (e.symm x)
  rw [e.apply_symm_apply] at z
  exact (z.trans n).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
