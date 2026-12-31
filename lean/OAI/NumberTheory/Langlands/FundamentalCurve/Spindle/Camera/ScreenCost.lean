module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Tint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Spectator
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.BeamLimits

/-!
# Costs before reading the film
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open scoped Matrix.Norms.Elementwise
open Reactor MeasureTheory
namespace Camera
variable (a : Camera U Λ H)

variable (p : Phase M w) (f : w.channel → J) (c : Col)

abbrev agate (b : Beam M U w J) (c i) := (a.pre b c i).g (a.chain w c i)

lemma rentH_eq (b : Beam M U w J) (i A B) :
    a.rentH b c i A B = a.rentL b c i A B + (a.agate b c i A B -
      cross M.kappa (a.agate b c i) A B) := by
  rw [rentL,← Sleeve.Lined.delta,rent,Form.add_app,Form.sub_app]
  unfold agate pre rentH chain
  ring

lemma agate_eq (i A B) :
    a.agate (settings U p f) c i A B =
      ∑ j, (a.chain w c i).mass j *
        ((a.placard w c i j).print (cutback f A) * (a.placard w c i j).print (cutback f B)) := by
  rw [agate,Chart.g_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (a.chain w c i).mass j = 0
  · simp [h]
  rw [← a.label_fee' p f _ _ _ h, ← a.label_fee' p f _ _ _ h]

variable [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]

omit [Fintype Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ] in
lemma fourth_fee (A) : ∃ d, ∀ᶠ i in U.f,
    ∑ j, (a.chain w c i).mass j * (a.θ (settings U p f) c i j A)^4 ≤ d := by
  obtain ⟨d,h⟩ := portion_cap (⊤ : a.scorecard w c) (f := fun x => (x.print (cutback f A))^4)
    (fun _ => by positivity) (a.pearl_print ..).quart
  refine ⟨d,h.mono fun i e => le_trans (Finset.sum_congr rfl (fun j _ => ?_)).le e⟩
  change _ = (a.chain w c i).mass j * ((a.placard w c i j).print _) ^ 4
  by_cases t : (a.chain w c i).mass j = 0
  · simp [t]
  rw [a.label_fee' _ _ _ _ _ t]

lemma agate_settles (A B) :
    ∃ t, Tendsto (fun i => a.agate (settings U p f) c i A B) U.f (𝓝 t) := by
  simp only [agate_eq]
  have q := a.crowded w c ((a.pearl_print w (cutback f A)).piece (a.pearl_print w (cutback f B)))
  exact ⟨_,q⟩

variable [Axial S] [EnergyTheory.{0}]

omit [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ] in
lemma rentL_lim (b : Beam M U w J) (A B) :
    Tendsto (fun i => a.rentL b c i A B) U.f (𝓝 0) :=
  Form.tendsto_iff.mp (a.e_cold b c) A B

lemma floor_cost (A B) :
    ∃ d, ∀ᶠ i in U.f, d ≤ a.rentH (settings U p f) c i A B := by
  let P (B A : Test J) :=
    ∃ t, Tendsto (fun i => a.rentH (settings U p f) c i A B) U.f (𝓝 t)
  have step (Z Y) (h : ∀ b x, P Z (probe b x)) : P Z Y := by
    suffices g : P Z (sym Y) by simpa only [P,fun i => (a.pre_ax (settings U p f) c i).sym] using g
    refine test_induction Y (p := P Z) ?_ h
    rintro X Y ⟨_,x⟩ ⟨_,y⟩
    simp only [P,Form.sub1]
    exact ⟨_,x.sub y⟩
  suffices z : P B A by
    obtain ⟨t,h⟩ := z
    exact ⟨t-1,h.eventually (le_mem_nhds (by linarith))⟩
  refine step B A fun b x => ?_
  simp only [P,Form.sym _ (probe b x) B]
  refine step _ B fun d y => ?_
  obtain ⟨_,h⟩ := a.agate_settles p f c (probe d y) (probe b x)
  simp only [P,rentH_eq,cross_probe]
  split
  · obtain ⟨_,k⟩ := a.agate_settles p f c (mix d y x) (mix d y x)
    exact ⟨_,(a.rentL_lim c (settings U p f) (probe d y) (probe b x)).add (h.sub (k.const_mul _))⟩
  · simp only [sub_zero]; exact ⟨_,(a.rentL_lim c (settings U p f) (probe d y) (probe b x)).add h⟩

lemma high_bounded {A} (h : A ∈ tests J) :
    ∃ d, ∀ᶠ i in U.f, ((a.high (settings U p f) c i).w A).toReal ≤ d := by
  obtain ⟨t,k⟩ := a.agate_settles p f c A A
  refine ⟨0+t+1, ?_⟩
  filter_upwards [((a.w_cold (settings U p f) c h).add k).eventually
    (ge_mem_nhds (show 0+t < 0+t+1 by linarith))] with i hi
  rw [high,Sleeve.Lined.high_wReal _ _ h ((a.low_ax (settings U p f) c i).finite A h)]
  exact hi

variable (w)

omit [EnergyTheory.{0}] in
lemma dummy_eq : dummy = probe 1 Stamp.left + probe 1 Stamp.right := by
  ext b i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [dummy,probe_apply,Stamp.left,Stamp.right,Matrix.vecMulVec]

omit [EnergyTheory.{0}] in
lemma A_pos (σ) : A σ ∈ tests (Fin 2) := by
  rw [A,dummy_eq]
  have tests_add {X Y} (h : X ∈ tests (Fin 2)) (g : Y ∈ tests (Fin 2)) : X + Y ∈ tests (Fin 2) :=
    fun b => by rw [map_add]; exact (h b).add (g b)
  exact tests_add (tests_add (probe_mem _ _) (tests_add (probe_mem _ _) (probe_mem _ _))) (probe_mem _ _)

private def net (β : ℝ) (σ : Bool) (q : LeafBox Λ w) :=
  read3 q.g (x σ + dummy) * read3 q.g (y σ) - β * read3 q.g (z σ)^2

omit [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ] [Axial S] [EnergyTheory.{0}] in
private lemma net_eq (i σ) :
    a.rentH (broadcast M U w) c i (x σ + dummy) (y σ) =
      a.rentL (broadcast M U w) c i (x σ + dummy) (y σ) +
      ∑ j, (a.chain w c i).mass j * net w M.a⁻¹ σ (a.placard w c i j) := by
  have e (g) : cross M.kappa g (x σ + dummy) (y σ) = M.a⁻¹ * g (z σ) (z σ) := by
    simp only [x,y,z,dummy_eq,Form.add1,cross_probe,ModeAlg.kappa]
    simp
  rw [rentH_eq,e,broadcast,a.agate_eq,a.agate_eq]
  simp only [net, ← LeafBox.repeat_test,
    sq,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ M.a⁻¹,← Finset.mul_sum]
  rfl

abbrev cost (σ) := salaryCost (a.publicEye w).toMeasure M.a⁻¹ σ 1 LeafBox.g

lemma cost_lim (σ) :
    Tendsto (fun i => a.rentH (broadcast M U w) c i (x σ + dummy) (y σ))
      U.f (𝓝 (Fintype.card c.pos * a.cost w σ)) := by
  have h : a.Glass w (net w M.a⁻¹ σ) :=
    ((a.pearl_read w (x σ + dummy)).piece (a.pearl_read w (y σ))).sub
      ((a.pearl_read w (z σ)).sq.mul _)
  simp only [net_eq,cost,salaryCost,Nat.cast_one,one_pow,one_mul]
  simpa only [zero_add] using!
    (a.rentL_lim c (broadcast M U w) (x σ + dummy) (y σ)).add (a.crowded w c h)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
