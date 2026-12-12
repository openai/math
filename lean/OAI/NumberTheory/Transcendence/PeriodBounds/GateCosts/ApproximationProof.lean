module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.KnotEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RepairFactor
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformShifts

/-!
# Quantum knots proof
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

namespace Repair
open ThetaGates
open scoped BigOperators

variable [InterpolationSystem] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] {n : ℕ} {D : ℝ}
  {l : Level}

local notation "page(" A ")" => Dome F.C F.Bin (F.page n A)
open scoped UpperHalfPlane
open Metric Set MeasureTheory

local notation "𝔻" => ball (0:ℂ) 1

lemma slide (j : l.F → Plane ℤ) :
    ∃ p, Valid l (l.slide j) p ∧ travel p (input l F n D) =
      loopKnot F n Bool D (fun f => red l.N (j f)) := by
  let p f := ComplexGL.perm (l.addA (-(j f)))
  refine ⟨p,fun _ => rfl,?_⟩
  have eq : block p = ComplexGL.perm (offset Bool (fun f => red l.N (j f))) := by
    have r v : red l.N (-v) = -red l.N v := by ext; simp [red]
    ext ⟨f,u,b⟩ ⟨f',v,c⟩
    by_cases h : f = f' <;>
      simp [p, h, Level.addA, r, offset, sub_eq_add_neg]
  rw [travel,eq,ride_perm]
  rfl

lemma zero : loopKnot F n Bool D (fun _ => red l.N 0) = input l F n D := by
  have eq : offset Bool (fun _ : l.F => red l.N 0) = 1 := by
    have z : red l.N 0 = 0 := by ext; simp [red] -- also ThetaGates.Abacus
    ext <;> simp [offset,z]
  rw [loopKnot,eq,← ride_perm,map_one,ride_one,run_id]

open scoped Matrix.Norms.L2Operator in
omit [InterpolationSystem] [Digit] in
private lemma openUnit : IsOpen {g : l.Cloud | IsUnit g} := Units.isOpen

open scoped Matrix.Norms.Elementwise in
lemma draw [F.MatchedTemperature] (hD : 0 ≤ D)
    {u : ℂ → l.Cloud} {a : Circle → l.Cloud} {s : Set l.Cloud}
    (h : DifferentiableOn ℂ u 𝔻) (t : Trace u a)
    (c : IsCompact s) (v : MapsTo u 𝔻 s) (b : range a ⊆ s) (g : ∀ y ∈ s, IsUnit y) :
    Solves (fun z => travel (unitsOrOne (u z)) (input l F n D))
      (fun z => travel (unitsOrOne (a z)) (input l F n D)) := by
  have mem : input l F n D ∈ readers F n l.F l.Wire 1 :=
    ⟨_,_,_,neg_nonpos.mpr hD,by simp, by simp,rfl⟩
  let r y := travel (unitsOrOne y) (input l F n D)
  have con y (hy : y ∈ s) : ContinuousAt r y :=
    (modest_readers _).tendsto mem
      (shroudAll_cont.continuousAt (openUnit.mem_nhds (g y hy))) tendsto_const_nhds
  have cont : ContinuousOn r s := fun _ hy => (con _ hy).continuousWithinAt
  exact ⟨⟨(c.image_of_continuousOn cont).isBounded.subset (by rintro _ ⟨z,hz,rfl⟩;exact ⟨_,v hz,rfl⟩),
    t.radial.mono fun ζ w => (con _ (b ⟨_,rfl⟩)).tendsto.comp w⟩,
    (modest_readers _).wholo_shroud (.const _ _) (fun _ _ => mem) (fun _ hz => g _ (v hz)) h⟩

omit [InterpolationSystem] [Digit] in
lemma relative {C : ℝ} {τ : ℍ} {β : Plane ℝ} {w : l.Half}
    (t : l.Fringe τ β w C) (δ : l.F → ℂ) (small : ∀ f, δ f ∈ ball 0 C⁻¹) :
    (fun f => ctrl (fun p => l.relative τ β w p (δ f))) =
      l.test (fun f _ => t.sq (δ f)) * (fun f => ctrl (fun p => t.m p (δ f))) := by
  -- as Tie.hit_eq for a concrete fringe
  funext f
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Pi.mul_apply, Level.test, Matrix.diagonal_mul, ctrl_apply, t.rel _ _ (small f),ctrl_apply]
  simp

omit [InterpolationSystem] [Digit] in
private lemma bundle {A : Prop} {X : Type} {B P : X → Prop} (x : X) (hx : B x)
    (h : ∀ x, B x → A ∧ P x) : A ∧ ∀ x, B x → P x :=
  ⟨(h _ hx).1, fun _ hv => (h _ hv).2⟩

end Repair

open ThetaGates Repair Metric Set MeasureTheory
open scoped UpperHalfPlane

theorem knotDrawingEstimates : KnotDrawingEstimates where
  slide _ _ _ _ _ _ _ _ := Repair.slide
  zero _ _ _ _ _ _ _ _ := Repair.zero
  wide _ _ _ _ _ _ _ _ _ hd _ u _ hi t :=
    letI := drip
    anarch _ _ _ _ hd ((Real.sqrt_nonneg _).trans hi) u t hi
  draw _ _ _ _ _ _ _ _ _ hd _ _ _ h t c v b g := by
    refine ⟨_,_,?_,?_,draw hd h t c v b g⟩
    · exact fun _ hz => shroudAll_val (g _ (v hz))
    · exact fun _ => shroudAll_val (g _ (b ⟨_,rfl⟩))
  perturb C hC := by
    have := loopPrice
    obtain ⟨E,hE,e⟩ := LoopPrice.moves C hC
    have z := one_le_mul_of_one_le_of_one_le hE hC
    refine ⟨E*C + E*C, by linarith only [z], ?_⟩
    have zz := le_add_of_nonneg_right (a := E*C) (zero_le_one.trans z)
    filter_upwards [e] with k ek rad l _ _ F _ _ _ n D hd eq τ β w t
    subst k
    obtain ⟨fa,mo⟩ := ek l F n D hd rfl (r := C)
    refine bundle 0 (fun _ => by simp [holeRadius,(Real.exp_pos _).le]) ?_
    intro δ small
    have h := t.success 0 (fun f => δ f + knotPoint τ β 0) F.k F.k_one rad
      (fun f => by simpa using small f)
    simp only [Pi.zero_apply,add_sub_cancel_right] at h
    obtain ⟨eq,tst,m,_⟩ := h
    have u := (mo _ _ m).units.2
    rw [eq, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u
    constructor
    · refine (fa _ hC u.1.1.2 (.hot _ ?_)).raise zz
      obtain ⟨r,p,d⟩ := t.hot
      have c := zero_le_one.trans hC
      exact ⟨r,p,d.trans (pow_le_pow_left₀ c (le_mul_of_one_le_right c F.k_one) _)⟩
    -- factor tags as ThetaGates.Fray
    have v := fa _ hC tst.unit (.diag _ tst.ne tst.bound)
    have p := fa _ hC u.2 (.tiny _ (fun i => (t.small i).2.1) (fun i => (t.small i).1)
      (fun i z h => ((t.small i).2.2 z h).1) (fun i z h => ((t.small i).2.2 z h).2) δ small rad)
    dsimp only
    rw [relative t _ (fun f => mem_ball_zero_iff.mpr ((small f).trans_lt rad))]
    exact ⟨tst,v.raise zz,p.raise zz,rfl,v.mul p⟩

section

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ) {l : Level} {τ : ℍ} {β : Plane ℝ} {k R : ℝ} {b : Frame}

lemma loops_simple (D : ℝ) (v : Voyage τ β k R (l.starts b τ)) :
    Simple (loops F n D v) := by
  let K (j : l.F → Plane ℤ) := loopKnot F n Bool D (fun f => red l.N (j f))
  change Simple (K ∘ v.knot)
  exact ⟨by rw [range_comp]; exact v.knot_finite.image K,
    (continuous_of_discreteTopology (f := K)).comp_aestronglyMeasurable v.knot_meas.aestronglyMeasurable⟩

end

theorem QuantumKnots.of_prerequisites [UniformThetaModification] [Edge.{1}] : QuantumKnots where
  represents _ _ _ _ h := ⟨_,shroudAll_val h,shroudAll_ctrl h⟩
  well := loops_simple
  approx K hK B hB hb := by
    have := knotDrawingEstimates
    have := loopPrice
    obtain ⟨C,hC,s⟩ := UniformThetaModification.ready K hK B hB hb
    obtain ⟨E,hE,e⟩ := LoopPrice.moves C hC
    have z := one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hE hC)
    refine ⟨C * (E*C) + C * (E*C), by linarith only [z], ?_⟩
    filter_upwards [s,e] with k m fee l
    filter_upwards [m l] with R t τ hτ β hβ b w v _ _ F _ _ _ hk n D hd g hg
    obtain ⟨u,a,S,p,hol,tr,c,r,nr,un,pay,budget,h0,edge⟩ := t τ hτ β hβ b w v
    obtain ⟨f,f',hf,hf',sol⟩ := KnotDrawingEstimates.draw l F n D hd hol tr c r nr un
    rw [mul_comm,add_mul]
    refine (dist_triangle _ (travel (f 0) (input l F n D)) _).trans (add_le_add ?_ ?_)
    swap
    · rw [dist_comm]
      exact ((fee l F n D hd hk).2 _ _ h0).bound _ _ hg (hf _ (mem_ball_self one_pos))
    refine (Edge.solvers.distance (Edge.solvers.solves (loops_simple ..)) sol).trans ?_
    apply le_trans (b := ∫ ζ, C * (E * p ζ) * F.unit n ∂OAI.Analysis.Harmonic.circleMeasure)
    · refine integral_mono_of_nonneg (.of_forall fun _ => dist_nonneg)
        (((pay.const_mul _).const_mul _).mul_const _) (.of_forall fun ζ => ?_)
      obtain ⟨_,q,eq⟩ := KnotDrawingEstimates.slide l F n D (v.knot ζ)
      beta_reduce
      rw [loops, ← eq]
      exact ((fee l F n D hd hk).2 _ _ (edge ζ)).bound _ _ q (hf' _)
    rw [integral_mul_const,integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left budget (zero_le_one.trans hE)) (zero_le_one.trans hC)) (F.unit_pos n).le

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
