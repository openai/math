module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Canticle
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointStatement
public import OAI.NumberTheory.Langlands.FundamentalCurve.Focus

/-!
# Fixed spectrum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Langlands

open Langlands.ArithmeticIntersections Arith Filter Topology Langlands.WireSys SubRightAct Refrain
open scoped Langlands.Ac

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {J : Subgroup G} {a : Profile G} {ε : ℝ}

theorem ThinStep.color (h : ThinStep J a ε) : ColorStep J a ε := ⟨h.1,h.2.1⟩

theorem ColorStep.inv [BorelSpace G] [IsTopologicalGroup G]
    (h : ColorStep J a ε) : ∀ z ∈ K J, a.right z = a := by
  classical
  rintro _ ⟨g,hg,rfl⟩
  change a.right (1,g) = a
  ext ⟨t,x⟩
  rw [Profile.right_apply]
  change a (t * 1⁻¹,x*g⁻¹) = a (t,x)
  rw [inv_one,mul_one,h.1 t (x*g⁻¹),h.1 t x]
  have e : x*g⁻¹ ∈ J ↔ x ∈ J :=
    ⟨fun hx ↦ by simpa using J.mul_mem hx hg, fun hx ↦ J.mul_mem hx (J.inv_mem hg)⟩
  simp only [e]

theorem ColorStep.small [Finite J] {U} (o : IsOpen U) (sub : (K J : Set (TimeGroup G)) ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, ColorStep J a δ → Function.support a ⊆ U := by
  classical
  have nh : ∀ᶠ t : ℝ in 𝓝 0, ∀ g : J, (Multiplicative.ofAdd t,(g:G)) ∈ U := by
    rw [eventually_all]
    intro g
    exact ((continuous_id'.ofAdd.prodMk continuous_const).continuousAt
      (o.mem_nhds (sub ⟨_,g.prop,rfl⟩)))
  obtain ⟨δ,p,le⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nh
  refine ⟨δ,p,?_⟩
  rintro a h ⟨t,g⟩ (ne : a (t,g) ≠ 0)
  rw [h.1] at ne
  split at ne
  next hg =>
    exact le (a := t.toAdd) (by rw [Metric.mem_closedBall, Real.dist_eq,sub_zero]; exact h.2 t ne) ⟨g,hg⟩
  · exact (ne rfl).elim

end

namespace Weather
variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

open Refrain Langlands.WireSys SubRightAct

variable (J : Subgroup G) {W : WireClass R}
variable (r : (fixed J s.D).sub.Regular)
  [Finite G] [T2Space G] [SecondCountableTopology G]
  [IntervalAPI] [TotalKit R] [CampBudget]
  [HavePointCore]
  (src : s.D.Structured)
include h r src

theorem fixedBearing : Bearing s (fixed J s.D) (K J) := by
  have bright : (fixed J s.D).Bright := ⟨h.fixedSpin J r .all⟩
  exact bearing (sub_fixed J _) src bright
    (bright.separated_of_shells (h.fixedShells J r h.hasTape)) (finite_K J).isCompact

variable [HaveRestricts]

theorem fixedFibers (x y : s.D.Spec) :
    s.D.res (fixed J s.D) x = s.D.res (fixed J s.D) y ↔
    ∃ g ∈ J, s.D.actPoint (1,g) x = y := by
  have d := h.fixedBearing J r src
  constructor
  · intro e
    obtain ⟨_,⟨g,hg,rfl⟩,t⟩ := d.fibers h (h.near (sub_fixed J _) d.compact) e
    exact ⟨g,hg,t⟩
  · rintro ⟨g,hg,rfl⟩
    exact (d.orbit_res h ⟨_,hg,rfl⟩ x).symm

variable [ClearAPI]

theorem fixedDetermination (x y : (fixed J s.D).Pt)
    (e : ∀ ε : ℝ, 0 < ε → ∃ a : Profile G, 0 < a.mass ∧ ColorStep J a ε ∧
      ∃ᶠ w in atTop, ∀ n : (t.T w).Neutral,
        (fixed J s.D).wsp x (X := n.inN) (l.kernel w a) =
          (fixed J s.D).wsp y (X := n.inN) (l.kernel w a)) :
    x = y := by
  have d := h.fixedBearing J r src
  refine Pt.injective (d.equal h ?_)
  intro U o k
  obtain ⟨ε,p,f⟩ := ColorStep.small o k
  obtain ⟨a,m,c,w⟩ := e ε p
  refine ⟨a,m,f a c, (w.and_eventually (eventually_ge_atTop 0)).mono ?_⟩
  rintro w ⟨eq,hw⟩ n
  have aux (z : (fixed J s.D).Pt) : (fixed J s.D).Answer z.toPoint (X := n.inN)
      (l.kernel w a) ((fixed J s.D).wsp z (X := n.inN) (l.kernel w a)) :=
    (h.camp h.hasTape r d.le).wsp (X := n.inN) (p := l.kernel w a)
      ((d.cod h).clear z) (h.fixedKernel J c.inv hw n)
  exact ⟨_, aux x, (eq n).symm ▸ aux y⟩

theorem fixedSame [BasedUniqueAPI] [ResolutionAPI false] [BasedLiftAPI false]
    (wt : W.HasTape t) : W.Same (fixed J s.D) := by
  have d := h.fixedBearing J r src
  exact d.same h (h.near (sub_fixed J _) d.compact) wt (h.fixedSpin J r W)
    (h.fixedShells J r wt)

end Weather

end OAI.NumberTheory.Langlands.FundamentalCurve
