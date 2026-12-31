module

public import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Insert
import OAI.NumberTheory.Langlands.Tensor.Limit
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete

/-!
# Complete geodesic extensions

We take the sites to be terms built with interpolations. By compactness,
we need only solve a finite set of interpolation constraints.

Once segments are available, take a metric ultrapower. Unlike taking
the metric completion this does not need any convexity of distance.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Extension

open Set Filter Topology Price

variable {X Y K : Type} [Field K]

/-- Formal interpolation tree. -/
inductive Term (X : Type)
  | leaf (x : X)
  | seg (x y : Term X) (t : Icc (0 : ℝ) 1)

open Term

def depth : Term X → ℕ
  | leaf _ => 0
  | seg x y _ => max (depth x) (depth y) + 1

structure Edge (X : Type) where
  x : Term X
  y : Term X
  t : Icc (0 : ℝ) 1

def Edge.z (e : Edge X) := seg e.x e.y e.t

/-- Constraint that the evaluation of a segment term is geometrically correct. -/
def Holds (p : Price Y K) (τ : Tariff K) (f : Term X → Y) (e : Edge X) : Prop :=
  p.gap τ (f e.x) (f e.z) = e.t * p.gap τ (f e.x) (f e.y) ∧
  p.gap τ (f e.z) (f e.y) = (1-e.t) * p.gap τ (f e.x) (f e.y)

variable [GaugeAPI] [UpgradeAPI] {R : Comparisons K} {τ : Tariff K}

/-- Solve finite constraints with a finite site set. Inductively we insert a fresh site
for the term of largest depth, leaving other constraints undisturbed. -/
theorem solve_finite [Finite Y] [Nonempty Y] {p : Price Y K}
    (hp : p.Law τ) (hpr : p.Respects R) (hR : R.Extends τ)
    (g : X → Y) (s : Finset (Edge X)) :
    ∃ (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (q : Price Z K) (f : Term X → Z),
      q.Law τ ∧ q.Respects R ∧ q.along (f ∘ leaf) = p.along g ∧ ∀ i ∈ s, Holds q τ f i := by
  classical
  induction s using Finset.strongInductionOn with | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl|hs
  · let f : Term X → Y
      | leaf x => g x
      | seg .. => Classical.arbitrary Y
    exact ⟨Y, inferInstance, inferInstance, p, f, hp, hpr, rfl, by simp⟩
  obtain ⟨e, he, mx⟩ := s.exists_max_image (fun i => depth i.z) hs
  obtain ⟨Z, _, _, q, f, hq, hqr, old, hf⟩ := ih _ (Finset.erase_ssubset he)
  obtain ⟨q', hq', hqr', ext, segm⟩ := insert_site hq hqr hR (f e.x) (f e.y)
    (sub_nonneg.mpr e.t.property.2) e.t.property.1 (sub_add_cancel 1 _)
  let f' (w) := if w = e.z then none else some (f w)
  refine ⟨_, inferInstance, inferInstance, q', f', hq', hqr', ?_, ?_⟩
  · have : f' ∘ leaf = some ∘ (f ∘ leaf) := by ext; simp [f', Edge.z]
    rw [this, ← along_along, ext, old]
  · intro i hi
    have low (w) (hw : depth w ≤ max (depth i.x) (depth i.y)) :
        f' w = some (f w) :=
      ite_eq_right (ne_of_apply_ne depth
        ((Nat.lt_succ_of_le hw).trans_le (mx i hi)).ne)
    unfold Holds
    rw [low _ (le_max_left ..), low _ (le_max_right ..)]
    by_cases eq : i = e
    · subst i
      simpa only [f', ite_eq_left rfl] using segm
    · have : i.z ≠ e.z := by
        rcases i with ⟨_, _, _⟩
        rcases e with ⟨_, _, _⟩
        simpa only [Edge.z, ne_eq, Term.seg.injEq, Edge.mk.injEq] using eq
      rw [show f' i.z = some (f i.z) from ite_eq_right this, ← along_gap q' _ some,
        ← along_gap q' _ some, ← along_gap q' _ some, ext]
      exact hf i (Finset.mem_erase.mpr ⟨eq, hi⟩)


variable {p : Price X K} [Nonempty X]

/-- Solve finite constraints with a finite part of the old price fixed. -/
theorem solve_partial
    (hp : p.Law τ) (hpr : p.Respects R) (hR : R.Extends τ)
    (s : Finset X) (t : Finset (Edge X)) :
    ∃ (q : Price (Term X) K) (g : X → X), (∀ x ∈ s, g x = x) ∧ q.Law τ ∧ q.Respects R ∧
      q.along leaf = p.along g ∧ ∀ i ∈ t, Holds q τ id i := by
  classical
  let u := insert (Classical.arbitrary X) s
  have : Nonempty (↥u) := ⟨⟨_, Finset.mem_insert_self ..⟩⟩
  let f (x) : u := if hx : x ∈ u then ⟨x, hx⟩ else Classical.arbitrary (↥u)
  obtain ⟨Z, _, _, q, k, hq, hqr, old, segm⟩ :=
    solve_finite (hp.along Subtype.val) (hpr.along _) hR f t
  refine ⟨q.along k, Subtype.val ∘ f, ?_, hq.along _, hqr.along _, ?_, ?_⟩
  · intro x hx
    have hu : x ∈ u := Finset.mem_insert_of_mem hx
    simp [f, hu]
  · rw [along_along, old, along_along]
  · intro i hi
    simpa only [Holds, along_gap, id_eq] using segm i hi

/-- By ultralimit all constraints can now be imposed simultaneously. -/
theorem solve
    (hp : p.Law τ) (hpr : p.Respects R) (hR : R.Extends τ) :
    ∃ (Y : Type) (q : Price Y K) (f : X → Y),
      q.Law τ ∧ q.Respects R ∧ q.along f = p ∧
      ∀ x y : Y, ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → ∃ z,
        q.gap τ x z = b * q.gap τ x y ∧ q.gap τ z y = a * q.gap τ x y := by
  classical
  let I := Finset X × Finset (Edge X)
  let U : Ultrafilter I := Ultrafilter.of atTop
  let L : Filter I := U
  have high (i : I) : ∀ᶠ j in L, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  choose P g eg hP hPr old solved using fun i : I => solve_partial hp hpr hR i.1 i.2
  have fixed (x : X) : ∀ᶠ i in L, g i x = x :=
    (high ({x}, ∅)).mono fun i h => eg i x (h.1 (Finset.mem_singleton_self x))
  have segm (e : Edge X) : ∀ᶠ i in L, Holds (P i) τ id e :=
    (high (∅, {e})).mono fun i h => solved i e (h.2 (Finset.mem_singleton_self e))
  let o := Classical.arbitrary X
  have bounded (z : Term X) : ∃ b, ∀ᶠ i in L, (P i).gap τ z (leaf o) ≤ b := by
    induction z with
    | leaf x =>
      refine ⟨p.gap τ x o, ?_⟩
      filter_upwards [fixed x, fixed o] with i ex eo
      rw [← along_gap, old, along_gap, ex, eo]
    | seg x y t hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a+b+a, ?_⟩
      filter_upwards [ha, hb, segm ⟨x, y, t⟩] with i ia ib he
      refine ((hP i).gap_triangle _ x _).trans (add_le_add ?_ ia)
      rw [gap_comm]
      refine he.1.le.trans ?_
      refine (mul_le_of_le_one_left ((hP i).gap_nonneg x y) t.property.2).trans ?_
      refine ((hP i).gap_triangle x (leaf o) y).trans (add_le_add ia ?_)
      rwa [gap_comm]
  obtain ⟨q, hq, lim⟩ := exists_ultralimit (l := U) hP (leaf o) bounded
  refine ⟨_, q, leaf, hq, (isClosed_respects R).mem_of_tendsto lim (Eventually.of_forall hPr), ?_, ?_⟩
  · funext z
    rw [along_test]
    refine tendsto_nhds_unique (tendsto_pi_nhds.mp lim _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Test.eventually_relabel_eq (g := fun _ => id) fixed z] with i ei
    rw [← along_test (P i) leaf, old, along_test, ei, Test.relabel_id]
  · intro x y a b ha hb hab
    let e : Edge X := ⟨x, y, b, hb, by linarith⟩
    have k := tendsto_gap lim hq.toWeakLaw
    refine ⟨e.z, ?_, ?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq (k ..) ((k ..).const_mul b)
        ((segm e).mono fun _ h => h.1)
    · rw [show a = 1-b by linarith]
      exact tendsto_nhds_unique_of_eventuallyEq (k ..) ((k ..).const_mul (1-b))
        ((segm e).mono fun _ h => h.2)

end OAI.NumberTheory.Langlands.Tensor.Extension

/-! ## Completeness via metric ultrapower -/

namespace OAI.NumberTheory.Langlands.Tensor.Extension

open Filter Topology Price

variable {X Y K : Type} [Field K] {p : Price X K}
  {τ : Tariff K} {R : Comparisons K}

section

variable [PseudoMetricSpace X]

theorem along_eq (hp : p.MetricLaw τ) (f g : Y → X) (h : ∀ y, dist (f y) (g y) = 0) :
    p.along f = p.along g := by
  have one_way (f g : Y → X) (k : ∀ y, dist (f y) (g y) = 0) : p.along g ≤ p.along f := by
    rw [Price.le_iff]
    intro α _ A t
    rw [along_eval, along_eval]
    simpa [hp.gap_eq, k] using hp.map_move f g A.on_support t
  exact le_antisymm (one_way g f (by intro; rw [dist_comm, h])) (one_way f g h)

/-- Descend price to the metric quotient. -/
theorem quotient (hp : p.MetricLaw τ) (pr : p.Respects R) (hs : HasSegments X) :
    HasSegments (SeparationQuotient X) ∧
    ∃ q : Price (SeparationQuotient X) K, q.MetricLaw τ ∧ q.Respects R ∧
      q.along SeparationQuotient.mk = p := by
  have dm (x y : X) : dist (SeparationQuotient.mk x) (SeparationQuotient.mk y) = dist x y :=
    rfl
  choose f hf using (SeparationQuotient.surjective_mk (X := X))
  constructor
  · intro x y a b ha hb hab
    rw [← hf x, ← hf y]
    obtain ⟨z, hz⟩ := hs (f x) (f y) ha hb hab
    exact ⟨.mk z, hz⟩
  · refine ⟨p.along f, ⟨hp.along f, ?_⟩, pr.along f, ?_⟩
    · intro x y
      rw [along_gap, hp.gap_eq, ← dm, hf, hf]
    rw [along_along, along_eq hp _ id (by
      intro x; rw [← dm, Function.comp_apply, hf, id_eq, dist_self])]
    exact funext fun z => by rw [along_test, Test.relabel_id]

/-- Take an ultrapower; lift prices by compactness. -/
theorem ultrapower [Nonempty X] (hp : p.MetricLaw τ) (pr : p.Respects R)
    (hs : HasSegments X) :
    ∃ (Y : Type) (_ : MetricSpace Y), CompleteSpace Y ∧ HasSegments Y ∧
      ∃ (q : Price Y K), q.MetricLaw τ ∧ q.Respects R ∧ ∃ f : X → Y, q.along f = p := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  let o := Classical.arbitrary X
  let O : ℕ → X := fun _ => o
  let Z := UltraLimit.Sequence u 1 O
  let const (x : X) : Z :=
    ⟨fun _ => x, dist x o, Eventually.of_forall fun _ => by simp [O]⟩
  have d (x y : Z) : Tendsto (fun i => dist (x.val i) (y.val i)) u (𝓝 (dist x y)) := by
    simpa using x.tendsto y
  have seg : HasSegments Z := by
    intro x y a b ha hb hab
    choose z dx dy using fun i => hs (x.val i) (y.val i) ha hb hab
    have L := ((d x y).const_mul b).congr (fun i => (dx i).symm)
    have R := ((d x y).const_mul a).congr (fun i => (dy i).symm)
    have bound : UltraBound u 1 O z := y.bound.trans (.of_tendsto (by simpa using R))
    exact ⟨⟨z, bound⟩, tendsto_nhds_unique (d ..) L, tendsto_nhds_unique (d ..) R⟩
  let P (i) : Price Z K := p.along (fun x => x.val i)
  have D (x y : Z) : Tendsto (fun i => (P i).gap τ x y) u (𝓝 (dist x y)) :=
    (d x y).congr (fun i => by unfold P; rw [along_gap, hp.gap_eq])
  have bd (x) : ∃ b, ∀ᶠ i in (u : Filter ℕ), (P i).gap τ x (const o) ≤ b := by
    obtain ⟨b, hb⟩ := exists_gt (dist x (const o))
    exact ⟨b, (D ..).eventually (ge_mem_nhds hb)⟩
  obtain ⟨r, hr, lim⟩ := exists_ultralimit (fun _ => hp.along _) _ bd
  have met : MetricLaw r τ := ⟨hr, fun x y =>
    tendsto_nhds_unique (tendsto_gap lim hr.toWeakLaw x y) (D x y)⟩
  have res : Respects r R := (isClosed_respects R).mem_of_tendsto lim
    (Eventually.of_forall fun _ => pr.along _)
  obtain ⟨sq, q, hq, rq, eq⟩ := quotient met res seg
  refine ⟨SeparationQuotient Z, inferInstance, ?_, sq, q, hq, rq,
    SeparationQuotient.mk ∘ const, ?_⟩
  · change CompleteSpace (UltraLimit u 1 O)
    exact UltraLimit.completeSpace_of_ci ⟨id, tendsto_id.mono_left (Ultrafilter.of_le _)⟩
  rw [← along_along, eq]
  funext z
  rw [along_test]
  refine tendsto_nhds_unique (tendsto_pi_nhds.mp lim _) (tendsto_const_nhds.congr ?_)
  intro i
  rw [along_test, Test.relabel_relabel]
  exact congrArg p (Test.relabel_id z).symm

end

variable [GaugeAPI] [UpgradeAPI]

theorem extend [Nonempty X] (hp : p.Law τ) (hpr : p.Respects R) (hR : R.Extends τ) :
    ∃ (Y : Type) (_ : MetricSpace Y), CompleteSpace Y ∧ HasSegments Y ∧
      ∃ (q : Price Y K), q.MetricLaw τ ∧ q.Respects R ∧ ∃ f : X → Y, q.along f = p := by
  obtain ⟨Z, r, k, hr, rr, eq, seg⟩ := solve hp hpr hR
  have : Nonempty Z := ⟨k (Classical.arbitrary X)⟩
  let : PseudoMetricSpace Z :=
    { dist := r.gap τ
      dist_self := hr.gap_self
      dist_comm := r.gap_comm τ
      dist_triangle := hr.gap_triangle }
  obtain ⟨Y, _, comp, hs, q, hq, rq, f, hf⟩ :=
    ultrapower (show MetricLaw r τ from ⟨hr, fun _ _ => rfl⟩) rr seg
  exact ⟨Y, inferInstance, comp, hs, q, hq, rq, f ∘ k,
    by rw [← along_along, hf, eq]⟩

public theorem extensionProof : ExtensionAPI where
  extension hp hna := by
    obtain ⟨Y, _, comp, hs, q, hq, _, eq⟩ :=
      extend hp hp.respects_contractions (extends_contractions hna)
    exact ⟨Y, inferInstance, comp, hs, q, hq, eq⟩

public theorem modularExtensionProof : ModularExtensionAPI where
  extension hR hS hp pr := extend hp pr (hR.extends_ hS)

end OAI.NumberTheory.Langlands.Tensor.Extension
