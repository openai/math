module

public import OAI.NumberTheory.Langlands.Price.Covariance
public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Finite-dimensional variations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Set Filter Topology

variable {C : TriCat.{0}} {P : Price C} {p : ℂ → Price C} {s : Set ℂ}

private lemma dual_diff {V : Submodule ℂ (C → ℂ)} [Module.Finite ℂ V]
    {f : ℂ → V} {z : ℂ}
    (h : ∀ X : C, DifferentiableWithinAt ℂ (fun w => (f w).1 X) s z)
    (l : Module.Dual ℂ V) :
    DifferentiableWithinAt ℂ (fun w => l (f w)) s z := by
  let N : Submodule ℂ (Module.Dual ℂ V) :=
    { carrier := {l | DifferentiableWithinAt ℂ (fun w => l (f w)) s z}
      zero_mem' := differentiableWithinAt_const _
      add_mem' := fun ha hb => DifferentiableWithinAt.add ha hb
      smul_mem' := fun c _ ha => DifferentiableWithinAt.const_smul ha c }
  have ann : N.dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => ?_
    rw [Submodule.mem_bot]
    refine Subtype.ext (funext fun X => ?_)
    exact (Submodule.mem_dualCoannihilator x).mp hx ((LinearMap.proj X).comp V.subtype) (h X)
  change l ∈ N
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := N), ann, Submodule.dualAnnihilator_bot]
  exact Submodule.mem_top

private def boundedCharges (P : Price C) : Submodule ℂ (C → ℂ) where
  carrier := {W | P.BddCharge W}
  zero_mem' := by
    change P.BddCharge _
    exact ⟨by intro _ _ _ _; simp, 0, le_rfl, by simp⟩
  add_mem' := fun a b => BddCharge.add a b
  smul_mem' := fun c _ a => BddCharge.mul a c

private lemma HoloOn.boundedVariation (h : HoloOn p s) {z : ℂ} (hz : z ∈ s)
    (c : ∀ᶠ w in 𝓝[s] z, P.BddCharge (p w).Z) :
    ∃ V : Submodule ℂ (C → ℂ), Module.Finite ℂ V ∧
      (∀ x : V, P.BddCharge x.1) ∧
      ∃ f : ℂ → V, ∀ᶠ w in 𝓝[s] z, (f w).1 = (p w).Z := by
  classical
  obtain ⟨S, fin, m⟩ := h.finite z hz
  let V := S ⊓ boundedCharges P
  refine ⟨V, Module.Finite.iff_fg.mpr (fin.of_le inf_le_left), fun x => x.2.2,
    fun w => if e : (p w).Z ∈ V then ⟨_,e⟩ else 0, ?_⟩
  filter_upwards [m,c] with w m c
  simp only [dite_eq_left (show (p w).Z ∈ V from ⟨m,c⟩)]

lemma HoloOn.differentiableOn_tangent (h : HoloOn p s)
    (b : ∀ z ∈ s, P.BddCharge (p z).Z) (X : C) :
    DifferentiableOn ℂ (fun z => P.tangent (p z).Z X) s := by
  intro z hz
  obtain ⟨V,fin,v,f,e⟩ := h.boundedVariation hz (P := P)
    (by filter_upwards [self_mem_nhdsWithin] using b)
  let l : Module.Dual ℂ V := {
    toFun := fun x => P.tangent x.1 X
    map_add' := fun x y => (v x).tangent_add (v y) X
    map_smul' := fun c x => P.tangent_mul c _ X }
  have d Y : DifferentiableWithinAt ℂ (fun w => (f w).1 Y) s z :=
    (h.differentiableOn Y z hz).congr_of_eventuallyEq_of_mem
      (e.mono (fun _ hw => congrFun hw Y)) hz
  exact (dual_diff d l).congr_of_eventuallyEq_of_mem
    (e.mono fun _ hw => congrArg (fun W => P.tangent W X) hw.symm) hz

lemma HoloOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E → Price C} {s u : Set E} (h : HoloOn p s) (us : u ⊆ s) : HoloOn p u where
  continuousOn := h.continuousOn.mono us
  differentiableOn X := (h.differentiableOn X).mono us
  finite z hz := by
    obtain ⟨V,fin,m⟩ := h.finite z (us hz)
    exact ⟨V,fin,m.filter_mono (nhdsWithin_mono _ us)⟩

variable {ι : Type} [Fintype ι]

lemma BddCharge.euclidean {A : C → EuclideanSpace ℂ ι}
    (h : ∀ i, P.BddCharge (fun X => A X i)) : P.BddCharge A where
  charge := by intro X Y Z cut; ext i : 1; exact (h i).charge cut
  bound := by
    choose K k b using fun i => (h i).bound
    refine ⟨√(∑ i, K i ^ 2), Real.sqrt_nonneg _, fun X => le_of_sq_le_sq ?_
      (mul_nonneg (Real.sqrt_nonneg _) (P.mass_nonneg X))⟩
    rw [EuclideanSpace.norm_sq_eq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (K i))), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (b i X) _

/-- A vector charge which senses local variations: the difference of
nearby charges is small relative to this charge, even on real linear
combinations of objects (we only test two-term combinations). -/
@[expose] def Senses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℂ → Price C) (A : C → E) (z : ℂ) : Prop :=
  ∀ L > 0, ∀ᶠ w in 𝓝 z, ∀ X Y : C, ∀ m n : ℝ,
    ‖m • ((p z).Z X - (p w).Z X) - n • ((p z).Z Y - (p w).Z Y)‖ ≤
      L * ‖m • A X - n • A Y‖

lemma Senses.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : C → E} {z : ℂ} (h : Senses p A z) {k : ℝ} (hk : 0 < k) :
    Senses p (fun X => k • A X) z := by
  intro L l
  filter_upwards [h (L*k) (by positivity)] with w hw
  intro X Y m n
  rw [smul_comm m, smul_comm n, ← smul_sub, norm_smul, Real.norm_of_nonneg hk.le, ← mul_assoc]
  exact hw _ _ _ _

private lemma senses_repr {z : ℂ}
    (A : C → EuclideanSpace ℂ ι) (r : ι → ℂ → ℂ)
    (cr : ∀ i, ContinuousAt (r i) z)
    (h : ∀ᶠ w in 𝓝 z, ∀ X, ∑ i, r i w * A X i = (p w).Z X) :
    Senses p A z := by
  have t : ContinuousAt (fun w => ∑ i, ‖r i z - r i w‖) z :=
    by fun_prop
  intro L l
  filter_upwards [h, t.tendsto.eventually_le_const (by simpa using l)] with w hw b
  intro X Y m n
  rw [← hw X, ← hw Y, ← h.self_of_nhds X, ← h.self_of_nhds Y,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b (norm_nonneg _)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (m • A X - n • A Y) i)
    (norm_nonneg _))
  rw [← norm_mul, ← sub_mul, ← sub_mul]
  apply le_of_eq
  congr 1
  change _ = _ * (m • A X i - n • A Y i)
  simp only [Complex.real_smul]; ring

/-- Local bounded vector charge sensing all variations. -/
lemma HoloOn.exists_sensor (h : HoloOn p s) {z : ℂ} (hz : s ∈ 𝓝 z) :
    ∃ n : ℕ, ∃ A : C → EuclideanSpace ℂ (Fin n),
      (p z).BddCharge A ∧ ∀ᶠ w in 𝓝 z, Senses p A w := by
  have zs := mem_of_mem_nhds hz
  obtain ⟨V,fin,v,f,e⟩ := h.boundedVariation (P := p z) zs (by
    filter_upwards [(h.continuousOn z zs).tendsto.eventually
      ((p z).eventually_close zero_lt_one)] with w hw
    exact hw.bddCharge)
  rw [nhdsWithin_eq_nhds.mpr hz] at e
  let n := Module.finrank ℂ V
  let b : Module.Basis (Fin n) ℂ V := Module.finBasis ℂ V
  let A : C → EuclideanSpace ℂ (Fin n) := fun X => WithLp.toLp 2 (fun i => (b i).1 X)
  refine ⟨n,A,BddCharge.euclidean (fun i => v (b i)),?_⟩
  filter_upwards [e.eventually_nhds, eventually_eventually_nhds.mpr hz] with w ew hw
  refine senses_repr A (fun i y => b.coord i (f y)) (fun i => ?_) ?_
  · have d X : DifferentiableWithinAt ℂ (fun y => (f y).1 X) s w :=
      (h.differentiableOn X w (mem_of_mem_nhds hw)).congr_of_eventuallyEq_of_mem
        ((ew.filter_mono nhdsWithin_le_nhds).mono fun y ey => congrFun ey X)
        (mem_of_mem_nhds hw)
    exact ((dual_diff d (b.coord i)).differentiableAt hw).continuousAt
  · filter_upwards [ew] with y ey
    intro X
    rw [← ey]
    let l : Module.Dual ℂ V := (LinearMap.proj X).comp V.subtype
    have h' := congrArg l (b.sum_repr (f y))
    simp only [map_sum, map_smul] at h'
    exact h'

end OAI.NumberTheory.Langlands.Price
