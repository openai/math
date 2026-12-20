module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.RankCircuits.QPrice
public import OAI.NumberTheory.RankCircuits.Place

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor

/-- Single state with price, at inverse temperature `k/t`. -/
structure State (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  t : ℕ
  pos : 0 < t
  price : QPrice S.Site v na (k / t)

/-- Convergence to the prescribed geometry. -/
structure Good {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    {na : Bool} {k : ℝ} (f : Filter (State S v na k)) : Prop where
  temp : Tendsto State.t f atTop
  step {x y : S.Site} {d : ℝ} (h : Scene.Step x y d) :
    Tendsto (fun i => i.price.dist x y) f (𝓝 d)
  core (h : na = true) (R : ℝ) :
    ∀ᶠ i in f, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      i.price.dist (S.core x) (S.core y) = dist x y
  core_fast (x y : ℝ) :
    Tendsto (fun i => (i.price.dist (S.core x) (S.core y) - dist x y) * Real.log i.t) f (𝓝 0)

/-- Ultralimit price, indexed over all states (so all such
representatives themselves form a fixed type). -/
structure Rep (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  u : Ultrafilter (State S v na k)
  good : Good u.toFilter

abbrev Cold (S : Scene) := Rep S (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
abbrev Hot (S : Scene) (p : Nat.Primes) := Rep S (NormedField.toAbsoluteValue (Cp p)) true
abbrev Warm (S : Scene) := Rep S (NormedField.toAbsoluteValue ℂ) false

variable {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}

/-- Convenient filter dot-notation. -/
abbrev Rep.f (P : Rep S v na k) := P.u.toFilter

section Flatten

variable {I : Type*} (u : Ultrafilter I) (p : I → Rep S v na k)

def Rep.bind : Rep S v na k where
  u := u.bind fun i => (p i).u
  good := by
    change Good (u.toFilter.bind fun i => (p i).f)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.temp hs
    · intro x y d h s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.step h hs
    · intro h R
      exact eventually_bind.mpr (.of_forall fun i => (p i).good.core h R)
    · intro x y s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.core_fast x y hs

lemma Rep.bind_eventually {q : State S v na k → Prop} :
    (∀ᶠ i in (Rep.bind u p).f, q i) ↔ ∀ᶠ j in u, ∀ᶠ i in (p j).f, q i :=
  eventually_bind

variable {X : Type*} [TopologicalSpace X] [RegularSpace X]
  {w : State S v na k → X} {f : Rep S v na k → X}

lemma Rep.tendsto_bind (h : ∀ r, Tendsto w r.f (𝓝 (f r))) :
    Tendsto (f ∘ p) u (𝓝 (f (Rep.bind u p))) := by
  intro s hs
  obtain ⟨t,ht,hc,sub⟩ := exists_mem_nhds_isClosed_subset hs
  have : ∀ᶠ j in u, ∀ᶠ i in (p j).f, w i ∈ t :=
    (Rep.bind_eventually u p).mp ((h _).eventually ht)
  exact this.mono fun j hj => sub (hc.mem_of_tendsto (h _) hj)

lemma Rep.range_compact (h : ∀ r, Tendsto w r.f (𝓝 (f r))) :
    IsCompact (range f) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hl
  have hh : ∀ᶠ x in l, ∃ y, f y = x := le_principal_iff.mp hl
  obtain ⟨x,y,_⟩ := hh.exists
  have : Nonempty (Rep S v na k) := ⟨y⟩
  choose! p hp using fun x (hx : ∃ y, f y = x) => hx
  exact ⟨_, mem_range_self _, tendsto_id'.mp
    ((Rep.tendsto_bind l p h).congr' (hh.mono hp))⟩

end Flatten

section Zoom

variable (c : ℝ) (hc : 0 < c) (k' : ℝ) (e : k' = k / c)

/-- Examine test inputs at c times their nominal locations;
divide prices by c. -/
def State.zoom (i : State S v na k) : State S v na k' where
  t := i.t
  pos := i.pos
  price :=
    have h : c⁻¹ * (k / i.t) = k' / i.t := by
      rw [e]; simp only [div_eq_mul_inv]; ring
    h ▸ ((i.price.pull (c • ·)).scale (inv_nonneg.mpr hc.le))

private lemma cast_price {a b : ℝ} (p : QPrice S.Site v na a) (h : a = b) :
    let p' : QPrice S.Site v na b := h ▸ p
    p'.dist = p.dist ∧ ∀ {X : Type} [Finite X] (L : Layout S.Site X) (t),
      p'.real L t = p.real L t := by
  subst b
  exact ⟨rfl, fun _ _ => rfl⟩

lemma State.zoom_dist (i : State S v na k) (x y) :
    (i.zoom c hc k' e).price.dist x y = c⁻¹ * i.price.dist (c • x) (c • y) := by
  dsimp only [State.zoom]
  rw [(cast_price _ _).1, QPrice.scale_dist, QPrice.pull_dist]

lemma State.zoom_real {X : Type} [Finite X] (i : State S v na k)
    (L : Layout S.Site X) (t) :
    (i.zoom c hc k' e).price.real L t = c⁻¹ * i.price.real (L.map (c • ·)) t := by
  dsimp only [State.zoom]
  rw [(cast_price _ _).2, QPrice.scale_real, QPrice.pull_real]

@[simp] lemma State.zoom_t (i : State S v na k) : (i.zoom c hc k' e).t = i.t := rfl

def Rep.zoom (P : Rep S v na k) : Rep S v na k' where
  u := P.u.map (State.zoom c hc k' e)
  good := by
    have d (x y : ℝ) : c⁻¹ * dist (c*x) (c*y) = dist x y := by
      rw [show dist (c*x) (c*y) = _ from dist_smul₀ c x y,
        Real.norm_of_nonneg hc.le, inv_mul_cancel_left₀ hc.ne']
    change Good (Filter.map (State.zoom c hc k' e) P.f)
    constructor
    · exact tendsto_map'_iff.mpr P.good.temp
    · intro x y r h
      rw [tendsto_map'_iff]
      cases h with
      | apt a p q =>
        simpa only [dist_smul₀, Scene.Apt.site_smul a hc.le,
          Real.norm_of_nonneg hc.le, inv_mul_cancel_left₀ hc.ne',
          Function.comp_def, State.zoom_dist] using
          (P.good.step (.apt a (c • p) (c • q))).const_mul c⁻¹
    · intro h R
      have f : MapsTo (c * ·) (Icc (-R) R) (Icc (-(c*R)) (c*R)) := by
        rw [← mul_neg]
        exact (monotone_id.const_mul hc.le).mapsTo_Icc
      rw [eventually_map]
      filter_upwards [P.good.core h (c*R)] with i hi
      intro x hx y hy
      rw [State.zoom_dist, Scene.smul_core hc.le, Scene.smul_core hc.le, hi _ (f hx) _ (f hy), d]
    · intro x y
      rw [tendsto_map'_iff]
      have h := (P.good.core_fast (c*x) (c*y)).const_mul c⁻¹
      rw [mul_zero] at h
      refine h.congr (fun i => ?_)
      rw [← mul_assoc, mul_sub, d, Function.comp_apply, State.zoom_dist,
        Scene.smul_core hc.le, Scene.smul_core hc.le, State.zoom_t]

lemma Rep.zoom_f (P : Rep S v na k) :
    (P.zoom c hc k' e).f = Filter.map (State.zoom c hc k' e) P.f := rfl

end Zoom

end OAI.NumberTheory.RankCircuits.PF
