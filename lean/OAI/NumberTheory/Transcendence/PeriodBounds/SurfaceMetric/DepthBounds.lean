module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LipschitzDistance

/-!
# Depth bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

theorem Reg.base_connected {p : T → S} (h : Reg p) : ConnectedSpace S :=
  haveI := h.connected
  h.surj.connectedSpace h.cover.continuous

variable [ChartedSpace ℂ S]

namespace Depth

variable (r s : Depth S) (g : ConformalMetric S)

theorem C_le_bound (x : S) : r.C ≤ r.bound g x := by
  exact le_mul_of_one_le_right r.pos.le
    (Real.one_le_rpow (le_add_of_nonneg_right (g.d_nonneg ..)) r.m_nonneg)

theorem bound_pos (x : S) : 0 < r.bound g x := r.pos.trans_le (r.C_le_bound g x)

@[simp] theorem bound_base : r.bound g r.base = r.C := by simp [bound]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
def flat (x : S) (R : ℝ) (hR : 0 < R) : Depth S :=
  ⟨x,R,hR,0,le_rfl⟩

@[simp] theorem bound_flat (x : S) (R : ℝ) (hR : 0 < R) (y) :
    (flat x R hR).bound g y = R := by simp [flat,bound]

theorem exists_ge [Nonempty S] (R : ℝ) : ∃ t : Depth S, ∀ x, R ≤ t.bound g x :=
  ⟨flat (Classical.ofNonempty) (max 1 R) (by positivity), by simp⟩

section connected

variable [IsSurface S] [PreconnectedSpace S]

theorem continuous_bound : Continuous (r.bound g) := by
  let := g.metricSpace
  change Continuous fun x => r.C * (1 + dist r.base x) ^ r.m
  refine continuous_const.mul ?_
  exact (continuous_const.add (continuous_const.dist continuous_id)).rpow_const
    fun _ => Or.inr r.m_nonneg

theorem slide (x y : S) :
    r.bound g y ≤ r.bound g x * (1 + g.d x y)^r.m := by
  have := g.d_nonneg x y
  have hx := g.d_nonneg r.base x
  have hy := g.d_nonneg r.base y
  rw [bound,bound,mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ r.m_nonneg) r.pos.le
  linarith [g.d_triangle r.base x y, mul_nonneg hx this]

theorem slide_le (x y : S) {u : ℝ} (hu : r.m ≤ u) :
    r.bound g y ≤ r.bound g x * (1 + g.d x y)^u :=
  (r.slide g x y).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (g.d_nonneg ..)) hu)
    (r.bound_pos g x).le)

theorem exists_add :
    ∃ t : Depth S, ∀ x, r.bound g x + s.bound g x ≤ t.bound g x := by
  let y := r.base
  refine ⟨⟨y, _, add_pos (r.bound_pos g y) (s.bound_pos g y),
    max r.m s.m, r.m_nonneg.trans (le_max_left ..)⟩, fun x => ?_⟩
  exact (add_le_add (r.slide_le g y x (le_max_left ..)) (s.slide_le g y x (le_max_right ..))).trans_eq
    (add_mul _ _ _).symm

theorem exists_mul :
    ∃ t : Depth S, ∀ x, r.bound g x * s.bound g x ≤ t.bound g x := by
  let y := r.base
  refine ⟨⟨y, _, mul_pos (r.bound_pos g y) (s.bound_pos g y),
    _, add_nonneg r.m_nonneg s.m_nonneg⟩, fun x => ?_⟩
  refine (mul_le_mul (r.slide g y x) (s.slide g y x)
    (s.bound_pos g x).le ((r.bound_pos g x).le.trans (r.slide g y x))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (by linarith [g.d_nonneg y x])]
  rfl

end connected

end Depth

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {r s : Depth S} {g : ConformalMetric S} {p : T → S} {f : T → X}
  {ρ : deck p →* (X ≃ᵢ X)}

theorem Depth.Span.mono (h : r.Span g p f) (hle : ∀ x, r.bound g x ≤ s.bound g x) :
    s.Span g p f := fun _ => (h _).mono (hle _)

theorem Depth.span_const (r : Depth S) (g : ConformalMetric S) (p : T → S) (y : X) :
    r.Span g p (fun _ => y) :=
  fun _ => (g.tension_const p y _).mono (r.bound_pos g _).le

theorem Depth.Span.nonexp (h : r.Span g p f) {F : X → Y}
    (hF : ∀ a b, dist (F a) (F b) ≤ dist a b) :
    r.Span g p (F ∘ f) :=
  fun _ => (h _).nonexp hF

theorem ConformalMetric.BondDomination.pair {u : T → Y} {x K}
    (hf : g.BondDomination p f x K) (hu : g.BondDomination p u x K) :
    g.BondDomination p (fun t => (f t, u t)) x K :=
  fun _ hC => ((hf _ hC).and (hu _ hC)).mono fun _ h => max_le h.1 h.2

theorem Depth.Span.pair {u : T → Y} (hf : r.Span g p f) (hu : r.Span g p u) :
    r.Span g p (fun t => (f t, u t)) :=
  fun _ => (hf _).pair (hu _)

theorem Tilt.add {A : Type*} {l : Filter A} {a b d : A → ℝ} {K L}
    (h : Tilt l a d K) (h' : Tilt l b d L) :
    Tilt l (fun x => a x + b x) d (K+L) := by
  intro C hC
  obtain ⟨R,hR,hr⟩ := exists_between (show K < C-L by linarith)
  filter_upwards [h _ hR, h' (C-R) (by linarith)] with x ha hb
  exact (add_le_add ha hb).trans_eq (by rw [← add_mul, add_sub_cancel])

theorem ConformalMetric.BondDomination.to_dist {u : T → X} {x K L}
    (hf : g.BondDomination p f x K) (hu : g.BondDomination p u x L) :
    g.BondDomination p (fun t => dist (f t) (u t)) x (K+L) :=
  (hf.tilt.add hu.tilt).weaken (Eventually.of_forall fun _ => dist_dist_dist_le ..)

theorem ConformalMetric.BondDomination.eventually {x K L}
    (h : g.BondDomination p f x K) (hle : K < L) :
    ∀ᶠ y in 𝓝 x, g.BondDomination p f y L := by
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_id).eventually
    (eventually_eventually_nhds.mpr (h L hle))] with y hy
  exact Tilt.of_le hy (fun _ => g.d_nonneg ..)

theorem ConformalMetric.BondDomination.on_deck {x K}
    (h : g.BondDomination p f x K) (he : Equivariant ρ f)
    (γ : deck p) :
    g.BondDomination p f (γ.val x) K := by
  rw [← tension_pre_iff (γ.val.map_nhds_eq x), show p ∘ γ.val = p from funext γ.property,
    show f ∘ γ.val = (ρ γ) ∘ f from funext (he γ)]
  exact h.nonexp (fun _ _ => ((ρ γ).dist_eq ..).le)

theorem ConformalMetric.BondDomination.fiber {x K}
    (h : g.BondDomination p f x K) (he : Equivariant ρ f)
    (hp : Reg p) {y} (hy : p y = p x) :
    g.BondDomination p f y K := by
  obtain ⟨γ,rfl⟩ := hp.transitive hy.symm
  exact h.on_deck he γ

theorem Equivariant.tension_compact (he : Equivariant ρ f) (hp : Reg p)
    (ht : ∀ x, ∃ K, g.BondDomination p f x K)
    {s : Set S} (hs : IsCompact s) :
    ∃ K, ∀ x, p x ∈ s → g.BondDomination p f x K := by
  let U (K : ℝ) := p '' interior {x | g.BondDomination p f x K}
  have um : Monotone U := fun _ _ h => image_mono (interior_mono
    (fun _ hx => ConformalMetric.BondDomination.mono hx h))
  obtain ⟨K,hK⟩ := hs.elim_directed_cover U
    (fun _ => hp.cover.isOpenMap _ isOpen_interior)
    (by
      intro y _
      obtain ⟨x,rfl⟩ := hp.surj y
      obtain ⟨L,hL⟩ := ht x
      obtain ⟨K,hK⟩ := exists_gt L
      exact mem_iUnion.mpr ⟨K, x, mem_interior_iff_mem_nhds.mpr (hL.eventually hK), rfl⟩)
    um.directed_le
  exact ⟨K, fun x hx => by
    obtain ⟨y,hy,heq⟩ := hK hx
    exact ConformalMetric.BondDomination.fiber (interior_subset hy) he hp heq.symm⟩

theorem Admissible.of_tension [CompactSpace S]
    (hp : Reg p) (he : Equivariant ρ f)
    (ht : ∀ x, ∃ K, g.BondDomination p f x K) :
    Admissible g ρ f := by
  obtain ⟨K,hK⟩ := he.tension_compact hp ht isCompact_univ
  have := hp.base_connected
  obtain ⟨r,hr⟩ := Depth.exists_ge g K
  exact ⟨he, r, fun x => (hK x trivial).mono (hr _)⟩

theorem Admissible.tension (h : Admissible g ρ f) (x : T) :
    ∃ K, g.BondDomination p f x K := by
  obtain ⟨_, h⟩ := h.span
  exact ⟨_, h x⟩

theorem Admissible.continuous [IsSurface S]
    (h : Admissible g ρ f) (hp : Continuous p) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x =>
    (h.tension x).elim fun _ hx => hx.continuousAt hp.continuousAt

theorem Admissible.common [IsSurface S]
    {σ : deck p →* (Y ≃ᵢ Y)} {u : T → Y}
    (hf : Admissible g ρ f) (hu : Admissible g σ u) (hp : Reg p) :
    ∃ r : Depth S, r.Span g p f ∧ r.Span g p u := by
  have := hp.base_connected
  obtain ⟨r,hr⟩ := hf.span
  obtain ⟨s,hs⟩ := hu.span
  obtain ⟨t,ht⟩ := r.exists_add s g
  exact ⟨t, hr.mono (fun x => (le_add_of_nonneg_right (s.bound_pos g x).le).trans (ht x)),
    hs.mono (fun x => (le_add_of_nonneg_left (r.bound_pos g x).le).trans (ht x))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
