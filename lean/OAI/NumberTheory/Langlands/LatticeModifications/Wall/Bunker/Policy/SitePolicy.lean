module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Site
public import OAI.NumberTheory.Langlands.WallPolicy

/-!
# Fidelity of site measurements
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

namespace Policy

variable (p : B.Policy)
include p

/-- Capture compatible touch readings. -/
def site (y : ∀ i, (B.M i).param.Touch)
    (h : ∀ ⦃i j f⦄, f ∈ B.moves i j → f.Match (B.depth i) (B.depth j) (y i) (y j)) :
    B.Site where
  eval i := B.depth i • (y i).eval
  gauge i := (y i).gauge (p.day i).good.toRegular (p.positive i).le
  compat hf d := h hf d

lemma fee_site (y) (h) (i) (d) :
    B.fee i d (p.site y h) = B.depth i * (y i).eval d := rfl

lemma limit (U : Ultrafilter B.Site) :
    ∃ x, ∀ a ∈ B.costs, Tendsto a U (𝓝 (a x)) := by
  obtain ⟨x, h⟩ := limit_site (U := U) (fun i => (p.day i).rows) (fun i x => x.eval i)
    (fun i => .of_forall fun x => x.gauge i)
    (fun _ _ _ hf d => .of_forall fun x => x.compat hf d)
  refine ⟨x, fun a ha => ?_⟩
  obtain ⟨i, d, rfl⟩ := p.mem_costs.mp ha
  exact h i d

private lemma cone_touch (n) (z : (B.M n).param.Touch) :
    ∃ u : ∀ j, B.Fee j →ₗ[ℝ] ℝ, ∀ ⦃j f⦄, f ∈ B.moves j n →
      Parameter.Gauge (B.depth j) (u j) ∧
      ∀ d, u j d = B.depth n * z.eval (f.fee d) := by
  have step (j) : ∃ u : B.Fee j →ₗ[ℝ] ℝ, ∀ f ∈ B.moves j n,
      Parameter.Gauge (B.depth j) u ∧ ∀ d, u d = B.depth n * z.eval (f.fee d) := by
    by_cases h : B.Below j n
    · obtain ⟨f, hf⟩ := h
      obtain ⟨y, hy⟩ := (p.transfer hf).down z
      refine ⟨B.depth j • y.eval, fun g hg => ?_⟩
      obtain rfl := p.uniq hf hg
      exact ⟨y.gauge (p.day j).good.toRegular (p.positive j).le, fun d => (hy d).symm⟩
    · exact ⟨0, fun _ hf => (h (below hf)).elim⟩
  choose u hu using step
  exact ⟨u, fun j f => hu j f⟩

lemma realize (i) (y : (B.M i).param.Touch) :
    ∃ x : B.Site, ∀ d, B.fee i d x = B.depth i * y.eval d := by
  have := p.neBot
  let U := Ultrafilter.of B.skyfilter
  have h (k) : ∀ᶠ n in U, B.Below k n :=
    (B.eventually_below k).filter_mono (Ultrafilter.of_le _)
  have step : ∀ᶠ n in U, ∃ u : ∀ j, B.Fee j →ₗ[ℝ] ℝ,
      (∀ d, u i d = B.depth i * y.eval d) ∧
      ∃ z : (B.M n).param.Touch, ∀ ⦃j f⦄, f ∈ B.moves j n →
        Parameter.Gauge (B.depth j) (u j) ∧
        ∀ d, u j d = B.depth n * z.eval (f.fee d) := by
    filter_upwards [h i] with n hn
    obtain ⟨_, hf⟩ := hn
    obtain ⟨z, hz⟩ := (p.transfer hf).up y
    obtain ⟨u, hu⟩ := p.cone_touch n z
    exact ⟨u, fun d => ((hu hf).2 d).trans (hz d), z, hu⟩
  obtain ⟨u, hu⟩ := step.choice
  have g (j) : ∀ᶠ n in U, Parameter.Gauge (B.depth j) (u n j) := by
    filter_upwards [hu, h j] with n hn h'
    obtain ⟨_, hz⟩ := hn.2
    obtain ⟨_, hf⟩ := h'
    exact (hz hf).1
  have c : ∀ ⦃j k f⦄, f ∈ B.moves j k → ∀ d, ∀ᶠ n in U, u n k (f.fee d) = u n j d := by
    intro j k f hf d
    filter_upwards [hu, h k] with n hn h'
    obtain ⟨_, hz⟩ := hn.2
    obtain ⟨_, hg⟩ := h'
    exact ((hz hg).2 _).trans ((hz (p.comp hg hf)).2 d).symm
  obtain ⟨x, hx⟩ := limit_site (fun j => (p.day j).rows) _ g c
  exact ⟨x, fun d => tendsto_nhds_unique_of_eventuallyEq (hx i d) tendsto_const_nhds
    (hu.mono fun n hn => hn.1 d)⟩

lemma fee_nonneg (d : B.Fee i) : 0 ≤ B.fee i d ↔ VDivR.Effective d := by
  refine ⟨fun h => ?_, nonneg_fee⟩
  let r := (p.day i).rows.some
  refine r.effective fun j => ?_
  obtain ⟨x, hx⟩ := p.realize i (r.row j)
  exact nonneg_of_mul_nonneg_right ((h x).trans (hx d).le) (p.positive i)

lemma fee_le (d e : B.Fee i) : B.fee i d ≤ B.fee i e ↔ VDivR.Effective (e-d) := by
  rw [← p.fee_nonneg, map_sub, sub_nonneg]

lemma fee_injective (i) : Function.Injective (B.fee i) := by
  intro d e eqn
  have h := (p.fee_le _ _).mp eqn.le
  have h' := (p.fee_le _ _).mp eqn.ge
  exact (sub_eq_zero.mp ((p.day i).rows.some.salient (p.day i).good h
    (by rwa [neg_sub]))).symm

lemma bounded {a} (h : a ∈ B.costs) : ∃ c, ∀ x, a x ≤ c := by
  obtain ⟨i, d, rfl⟩ := p.mem_costs.mp h
  obtain ⟨c, hc⟩ := (p.day i).rows.some.bounded_gauges (B.depth i) d
  exact ⟨c, fun x => hc _ (x.gauge i)⟩

lemma fee_const (i) (r : ℝ) :
    B.fee i ((r / B.depth i) • VDivR.scalar _) = fun _ => r := by
  rw [map_smul, fee_scalar]
  exact funext fun _ => div_mul_cancel₀ _ (p.positive i).ne'

lemma const_mem (r : ℝ) : (fun _ => r) ∈ B.costs := by
  rw [← p.fee_const p.inhabited.some]
  exact B.fee_mem _ _

lemma rep_fee (d : B.Fee i) : B.rep i (B.fee i d) = d :=
  p.fee_injective i (B.has_fee i d)

lemma rep_eq {a d} (h : B.fee i d = a) : B.rep i a = d := h ▸ p.rep_fee d

variable {a b : B.Site → ℝ}

lemma rep_move (ha : B.Has i a) (hf : f ∈ B.moves i j) :
    B.rep j a = f.fee (B.rep i a) :=
  p.rep_eq ((fee_move hf _).trans ha)

lemma has_const (i) (r : ℝ) : B.Has i (fun _ => r) :=
  Function.invFun_eq ⟨_, p.fee_const i r⟩

lemma rep_zero (i) : B.rep i 0 = 0 := p.rep_eq (map_zero _)

lemma rep_add (ha : B.Has i a) (hb : B.Has i b) :
    B.rep i (a+b) = B.rep i a + B.rep i b :=
  p.rep_eq ((map_add _ _ _).trans (congrArg₂ _ ha hb))

lemma rep_sub (ha : B.Has i a) (hb : B.Has i b) :
    B.rep i (a-b) = B.rep i a - B.rep i b :=
  p.rep_eq ((map_sub _ _ _).trans (congrArg₂ _ ha hb))

lemma rep_smul (ha : B.Has i a) (r : ℝ) :
    B.rep i (r • a) = r • B.rep i a :=
  p.rep_eq ((map_smul _ _ _).trans (congrArg _ ha))

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
