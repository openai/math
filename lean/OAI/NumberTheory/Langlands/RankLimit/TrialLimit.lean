module

public import OAI.NumberTheory.Langlands.Search.Trial
public import OAI.NumberTheory.Langlands.RankLimit.Relaxes.Relax

/-!
# Passing Trial to limits
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    [CompleteLattice M] [Ranked M]
    (T : RankLimit U L c M)

/-- When passing to the limit on a pair of nested cuts,
the limiting increment is at least the proposed one.
The proposal may for example be defined using upper clipping. -/
def Revenue (q : ∀ i, L i → ℝ) (r : M → ℝ) : Prop :=
  ∀ x y, (∀ᶠ i in U.f, x i ≤ y i) →
    ∃ f : I → ℝ, Tendsto f U.f (𝓝 (r (T y) - r (T x))) ∧
      ∀ᶠ i in U.f, f i ≤ c i * (q i (y i) - q i (x i))

variable {T} {q s : ∀ i, L i → ℝ} {r t : M → ℝ}

theorem Revenue.add (h : T.Revenue q r) (h' : T.Revenue s t) :
    T.Revenue (fun i x => q i x + s i x) (fun y => r y + t y) := by
  intro x y hxy
  obtain ⟨f, hf, hf'⟩ := h x y hxy
  obtain ⟨g, hg, hg'⟩ := h' x y hxy
  rw [add_sub_add_comm]
  refine ⟨_, hf.add hg, ?_⟩
  filter_upwards [hf', hg'] with i hi hi'
  rw [add_sub_add_comm, mul_add]
  exact add_le_add hi hi'

theorem Revenue.mul (h : T.Revenue q r) {a : ℝ} (ha : 0 ≤ a) :
    T.Revenue (fun i x => a * q i x) (fun y => a * r y) := by
  intro x y hxy
  obtain ⟨f, hf, hf'⟩ := h x y hxy
  rw [← mul_sub]
  refine ⟨_, hf.const_mul a, ?_⟩
  filter_upwards [hf'] with i hi
  rw [← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi ha

variable [∀ i, CutOK (L i)] [CutOK M]

/-- Traces of upper-clipped scores on subcuts converge. -/
def CapsTrace (T : RankLimit U L c M) (p : ∀ i, Score (L i)) (z : Score M) : Prop :=
  ∀ (x : ∀ i, L i) (a : ℝ),
    Tendsto (fun i => c i * (p i ⊓ .constant a).pair (.ind (x i)))
      U.f (𝓝 ((z ⊓ .constant a).pair (.ind (T x))))

open Search

private theorem pass_add {f : I → EReal} {g : I → ℝ} {x : EReal} {y : ℝ}
    (hf : Tendsto f U.f (𝓝 x)) (hg : Tendsto g U.f (𝓝 y)) :
    Tendsto (fun i => f i + g i) U.f (𝓝 (x+y)) :=
  Tendsto.comp (EReal.continuousAt_add (.inr (EReal.coe_ne_bot y)) (.inr (EReal.coe_ne_top y)))
    (hf.prodMk_nhds (EReal.tendsto_coe.mpr hg))

private theorem mul_add_le {a b : EReal} {x y z c : ℝ} (hc : 0 ≤ c)
    (h : a + x ≤ b + y) (hz : z ≤ c * x) :
    c * a + z ≤ c * b + ↑(c * y) := by
  have hc' : (0 : EReal) ≤ c := EReal.coe_nonneg.mpr hc
  have h' := mul_le_mul_of_nonneg_left h hc'
  rw [EReal.left_distrib_of_nonneg_of_ne_top hc' (EReal.coe_ne_top _),
    EReal.left_distrib_of_nonneg_of_ne_top hc' (EReal.coe_ne_top _),
    ← EReal.coe_mul, ← EReal.coe_mul] at h'
  exact le_trans (by gcongr) h'

theorem Relaxes.trial {d e} (hd : T.Relaxes d e)
    {p : ∀ i, Score (L i)} {z : Score M} (hp : T.CapsTrace p z)
    (h : ∀ᶠ i in U.f, Trial (d i) (q i) (p i)) (hq : T.Revenue q r) : Trial e r z := by
  rw [trial_increment]
  intro t v
  by_cases hv : e v = ⊥
  · exact ⟨v, le_rfl, by simp [hv]⟩
  obtain ⟨x, rfl, hx⟩ := hd.attain v hv
  obtain ⟨y, hy⟩ := U.eventually_exists.mp (h.mono fun i hi =>
    (trial_increment.mp hi) t (x i))
  have hxy : ∀ᶠ i in U.f, y i ≤ x i := hy.mono fun _ hi => hi.1
  refine ⟨T y, T.mono hxy, ?_⟩
  obtain ⟨f, hf, hf'⟩ := hq y x hxy
  obtain ⟨a, ha, ha'⟩ := hd.upper y
  refine le_trans ?_ (add_le_add_left ha _)
  refine le_of_tendsto_of_tendsto (pass_add hx hf)
    (pass_add ha' ((hp x t).sub ((T.tendsto_rk y).const_mul t))) ?_
  filter_upwards [hy, T.nonneg, hf'] with i hi hc hfi
  have h' := mul_add_le hc hi.2 hfi
  rwa [mul_left_comm t, ← mul_sub]

end OAI.NumberTheory.Langlands.RankLimit
