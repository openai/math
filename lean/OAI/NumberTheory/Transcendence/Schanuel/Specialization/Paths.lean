module

public import OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.Approximation
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Central paths and arithmetic samples

Choose a puncture and paths realizing the prescribed endpoints and logarithms. The height and
approximation estimates in `ArithmeticPlane.ApproxData` control the sampled endpoints and
their conjugates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Holonomy ArithmeticPlane Filter Places

open scoped Topology

variable {ι J : Type} [Fintype ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ}
  {y z : Option ι → K} {U : Ultrafilter ℕ}

/-- Reference center (main slots). -/
structure Center (y z : Option ι → K) where
  pole : Pole
  t : Option ι → Dot pole
  points (i) : (t i).z = K.val (y i)
  logs (i) : (t i).log = K.val (z i)

theorem Center.exists (h : Counterexample y z K.val.toRingHom) :
    Nonempty (Center y z) := by
  have hf := (((Set.finite_range (K.val ∘ y)).preimage
    (Rat.cast_injective (α := ℂ)).injOn).insert (0 : ℚ)).insert 1
  obtain ⟨a, h1⟩ := hf.exists_notMem
  rw [Set.mem_insert_iff, not_or, Set.mem_insert_iff, not_or] at h1
  let p : Pole := ⟨a, h1.2.1, h1.1⟩
  have ex (i) : ∃ d : Dot p, d.log = K.val (z i) := by
    apply Dot.exists_log
    refine ⟨Complex.exp_ne_zero _, fun he => h1.2.2 ⟨i, ?_⟩⟩
    exact (h.exp i).symm.trans he
  choose d hd using ex
  refine ⟨⟨p, d, fun i => ?_, hd⟩⟩
  exact (Dot.exp_log (d i)).symm.trans ((congrArg Complex.exp (hd i)).trans (h.exp i))

variable (P : ApproxData J y z U)

lemma eval_one (n : ℕ) : P.eval 1 n = 1 := by
  have h := P.exp (P.center n) none
  rw [P.period (P.center n), Complex.exp_two_pi_mul_I, P.adv.y_none] at h
  exact h.symm

lemma epsUpdate (C : ℝ) :
    ∀ᶠ n in U, Real.exp (-((P.k n : ℝ) ^ (1 + P.η))) ≤ Real.exp (-C * P.k n) := by
  have kh := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp P.k_grows
  have hh := ((tendsto_rpow_atTop P.margin.1).comp kh).eventually (eventually_ge_atTop C)
  filter_upwards [hh, kh.eventually (eventually_gt_atTop 0)] with n hn hn0
  simp only [Function.comp_apply] at hn hn0
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, Real.rpow_add hn0, Real.rpow_one,
    mul_comm C]
  exact mul_le_mul_of_nonneg_left hn hn0.le

private lemma epsSmall {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n in U, Real.exp (-((P.k n : ℝ) ^ (1 + P.η))) < δ := by
  have kh := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp P.k_grows
  have mh := (tendsto_rpow_atTop (add_pos zero_lt_one P.margin.1)).comp kh
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp mh).eventually (gt_mem_nhds h)

variable {I : Type}

/-- Evaluate the tuple at the sampled point or one of its conjugates. -/
def echo (x : I → K) (n : ℕ) (σ : Arch) (i : I) : ℂ :=
  σ (P.eval (x i) n)

section
variable [Fintype I]

lemma height_echo (x : I → K) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in U, ∀ i, (P.μ n).h (echo P x n 1 i) ≤ (P.k n : ℝ) ^ c :=
  eventually_all.mpr fun i => P.height (x i) c hc

lemma close_echo_raw (x : I → K) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      dist (echo P x n σ) (K.val ∘ x) ≤ Real.exp (-((P.k n : ℝ) ^ (1 + P.η))) := by
  filter_upwards [eventually_all.mpr (fun i => P.close (x i))] with n hn
  intro u σ h
  exact (dist_pi_le_iff (Real.exp_pos _).le).mpr fun i => hn i u σ h

lemma close_echo (x : I → K) (C : ℝ) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      dist (echo P x n σ) (K.val ∘ x) ≤ Real.exp (-C * P.k n) := by
  filter_upwards [close_echo_raw P x, epsUpdate P C] with n hn hm
  exact fun u σ h => (hn u σ h).trans hm

lemma echo_eventually (x : I → K) {q : (I → ℂ) → Prop}
    (hq : ∀ᶠ a in 𝓝 (K.val ∘ x), q a) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u → q (echo P x n σ) := by
  obtain ⟨δ, h, hg⟩ := Metric.eventually_nhds_iff.mp hq
  filter_upwards [close_echo_raw P x, epsSmall P h] with n hn hm
  exact fun u σ hs => hg ((hn u σ hs).trans_lt hm)
end

variable {p : Pole}

/-- Echo on endpoint coordinates and lift by straight movement. -/
noncomputable def snap (t : Holonomy.Site p I) (x : Coord I → K)
    (n : ℕ) (σ : Arch) : Holonomy.Site p I :=
  t.go (echo P x n σ)

section
variable [Fintype I] (t : Holonomy.Site p I) (x : Coord I → K)

lemma sees_echo (h : t.z = K.val ∘ x) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u → t.Sees (echo P x n σ) :=
  echo_eventually P x (by rw [← h]; exact t.eventually_sees)

lemma snap_z (h : t.z = K.val ∘ x) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      (snap P t x n σ).z = echo P x n σ :=
  (sees_echo P t x h).mono fun _ hn u σ hs => Holonomy.Site.z_go (hn u σ hs)

lemma snap_eventually (h : t.z = K.val ∘ x) {q : Holonomy.Site p I → Prop}
    (hq : ∀ᶠ s in 𝓝 t, q s) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u → q (snap P t x n σ) := by
  have ht : Tendsto t.go (𝓝 t.z) (𝓝 t) := by
    have hd := Holonomy.Site.continuousAt_go t.sees_self
    have he : Tendsto t.go (𝓝 t.z) (𝓝 (t.go t.z)) :=
      hd.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    rwa [t.go_self] at he
  apply echo_eventually P x (q := q ∘ t.go)
  rw [← h]
  exact ht.eventually hq
end

namespace Center

-- We need only target endpoints in main slots.
variable (c : Center y z)

noncomputable def shadow (n : ℕ) (σ : Arch) (i : Option ι) : Dot c.pole :=
  (c.t i).go (echo P y n σ i)

lemma shadow_truth (hc : Continuous (Dot.log (p := c.pole))) :
    ∀ᶠ n in U, ∀ i u σ, σ ∈ P.packet n u →
      (shadow P c n σ i).z = echo P y n σ i ∧
      (shadow P c n σ i).log = P.L n σ i := by
  apply eventually_all.mpr
  intro i
  obtain ⟨s, hs, hz, hinj⟩ :=
    Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (K.val (z i))
  have hx : Tendsto (· i) (𝓝 (K.val ∘ y)) (𝓝 (c.t i).z) := by
    rw [c.points]
    exact (continuous_apply i).continuousAt
  have hgo : Tendsto (fun x : Option ι → ℂ => ((c.t i).go (x i)).log)
      (𝓝 (K.val ∘ y)) (𝓝 (K.val (z i))) := by
    have hg : Tendsto (fun x => (c.t i).go (x i)) (𝓝 (K.val ∘ y))
        (𝓝 ((c.t i).go (c.t i).z)) :=
      (Dot.continuousAt_go (c.t i).sees_self).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hx)
    rw [Dot.go_self] at hg
    rw [← c.logs]
    exact (hc.tendsto _).comp hg
  have hg := echo_eventually P y
    ((hx.eventually (c.t i).eventually_sees).and (hgo.eventually (hs.mem_nhds hz)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hz)
  filter_upwards [hg, epsSmall P hδ] with n hn he
  intro u σ hσ
  obtain ⟨hse, hm⟩ := hn u σ hσ
  have heq : (shadow P c n σ i).z = echo P y n σ i := Dot.z_go hse
  refine ⟨heq, hinj hm (hsub ((P.L_close hσ i).trans_lt he)) (Subtype.ext ?_)⟩
  change Complex.exp (shadow P c n σ i).log = _
  exact Dot.exp_log _ |>.trans (heq.trans (P.exp hσ i).symm)

end Center

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
