module

public import OAI.NumberTheory.Langlands.Tensor.CalculusChange
public import OAI.NumberTheory.Langlands.Tensor.TopologyCompact
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import OAI.NumberTheory.Langlands.Tensor.Price.Topology
public import OAI.NumberTheory.Langlands.Tensor.Move
public import OAI.NumberTheory.Langlands.Tensor.Rules
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-! # Limits of prices with locally bounded gaps -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

open Filter Topology

variable {X Y K : Type} [Field K]

/-- Eventual agreement at each site implies eventual agreement for any one test. -/
theorem Test.eventually_relabel_eq {ι : Type*} {l : Filter ι} {f g : ι → X → Y}
    (h : ∀ x, ∀ᶠ i in l, f i x = g i x) (z : Test X K) :
    ∀ᶠ i in l, relabel (f i) z = relabel (g i) z := by
  induction z using ind with | h A t =>
  have e : ∀ᶠ i in l, ∀ x ∈ A.support, f i x = g i x :=
    (eventually_all_finset _).mpr (fun x _ => h x)
  filter_upwards [e] with i hi
  rw [relabel_mk, relabel_mk, Format.map_congr _ _ hi]

namespace Price

theorem Respects.scale {R : Comparisons K} {p : Price X K}
    (h : p.Respects R) {r : ℝ} (hr : 0 ≤ r) : (p.scale r).Respects R := by
  intro Y _ _ f x y hxy
  rw [scale_along]
  exact mul_le_mul_of_nonneg_left (h f hxy) (WithBot.coe_le_coe.mpr hr)

theorem isClosed_respects (R : Comparisons K) :
    IsClosed {p : Price X K | p.Respects R} := by
  apply isClosed_iff_frequently.mpr
  intro p hp Y _ _ f x y h
  rw [along_test, along_test]
  have ev (z : Test X K) : Continuous (fun q : Price X K => q z) := continuous_apply z
  refine (isClosed_le (ev _) (ev _)).mem_of_frequently_of_tendsto
    (hp.mono fun q hq => ?_) tendsto_id
  simpa only [along_test, id_eq, Set.mem_ofPred_eq] using hq f h

/-- Compactness applies even if the bounds from one basepoint are only
eventual for each site separately. -/
theorem exists_ultralimit {ι : Type*} {l : Ultrafilter ι}
    {P : ι → Price X K} {τ}
    (hp : ∀ i, (P i).Law τ) (o : X)
    (hb : ∀ x, ∃ b, ∀ᶠ i in (l : Filter ι), (P i).gap τ x o ≤ b) :
    ∃ p : Price X K, p.Law τ ∧ Tendsto P l (𝓝 p) := by
  classical
  choose b bound using hb
  let f (i) (x) := if (P i).gap τ x o ≤ b x then x else o
  let Q (i) := (P i).along (f i)
  have cut (i x) : (P i).gap τ (f i x) o ≤ max (b x) 0 := by
    unfold f
    split
    · exact le_max_of_le_left ‹_›
    · rw [(hp i).gap_self]
      exact le_max_right ..
  let k x y := max (b x) 0 + max (b y) 0
  have bd (i x y) : (Q i).gap τ x y ≤ k x y := by
    unfold Q
    rw [along_gap]
    refine ((hp i).gap_triangle _ o _).trans (add_le_add (cut i x) ?_)
    rw [gap_comm]
    exact cut i y
  obtain ⟨p, ⟨law, _⟩, lim⟩ := (isCompact_law_gap_le τ k).ultrafilter_le_nhds'
    (l.map Q) (show ∀ᶠ i in (l : Filter ι), (Q i).Law τ ∧ _ from
      Eventually.of_forall fun i => ⟨(hp i).along _, bd i⟩)
  change Tendsto Q l (𝓝 p) at lim
  refine ⟨p, law, tendsto_pi_nhds.mpr fun z => (tendsto_pi_nhds.mp lim z).congr' ?_⟩
  have agree (x) : ∀ᶠ i in (l : Filter ι), f i x = id x :=
    (bound x).mono fun _ h => ite_eq_left h
  filter_upwards [Test.eventually_relabel_eq (g := fun _ => id) agree z] with i hi
  exact (along_test ..).trans (congrArg _ (hi.trans (Test.relabel_id z)))

end Price
open Price

namespace Comparisons

/-- Configurations in the spectrum: distances realized by a price. -/
@[expose] def Realizes (R : Comparisons K) (d : X → X → ℝ) : Prop :=
  ∃ p : Price X K, p.Law .trivial ∧ p.Respects R ∧ ∀ x y, p.gap .trivial x y = d x y

theorem realizes_dist_iff (R : Comparisons K) (X : Type) [PseudoMetricSpace X] :
    R.Realizes (dist (α := X)) ↔
      ∃ p : Price X K, p.MetricLaw .trivial ∧ p.Respects R := by
  constructor
  · rintro ⟨p, hp, r, d⟩
    exact ⟨p, ⟨hp, d⟩, r⟩
  · rintro ⟨p, hp, r⟩
    exact ⟨p, hp.toLaw, r, hp.gap_eq⟩

variable {R : Comparisons K} {d : X → X → ℝ}

theorem Realizes.pull (h : R.Realizes d) (f : Y → X) :
    R.Realizes (fun x y => d (f x) (f y)) := by
  obtain ⟨p, hp, r, g⟩ := h
  exact ⟨p.along f, hp.along _, r.along _, fun x y => by rw [along_gap, g]⟩

theorem Realizes.smul (h : R.Realizes d) {r : ℝ} (hr : 0 ≤ r) :
    R.Realizes (fun x y => r * d x y) := by
  obtain ⟨p, hp, z, g⟩ := h
  rcases hr.eq_or_lt with e|hr
  · subst r
    rcases isEmpty_or_nonempty X with _|⟨⟨o⟩⟩
    · exact ⟨p, hp, z, fun x => isEmptyElim x⟩
    refine ⟨_, hp.along (fun _ => o), z.along _, ?_⟩
    intro x y
    dsimp only
    rw [along_gap, hp.gap_self, zero_mul]
  · refine ⟨_, hp.scale_trivial hr, z.scale hr.le, ?_⟩
    intro x y
    dsimp only
    rw [← g]
    simpa [gap, width, Tariff.times_side] using p.scale_gap .trivial r hr x y

theorem isClosed_realizes (R : Comparisons K) (X : Type) :
    IsClosed {d : X → X → ℝ | R.Realizes d} := by
  rcases isEmpty_or_nonempty X with _|⟨⟨o⟩⟩
  · exact Set.Finite.isClosed (Set.toFinite _)
  refine isClosed_of_closure_subset fun d hd => ?_
  let S := {d : X → X → ℝ | R.Realizes d}
  have := mem_closure_iff_comap_neBot.mp hd
  let u := Ultrafilter.of (comap (Subtype.val : S → _) (𝓝 d))
  have lim : Tendsto Subtype.val (u : Filter S) (𝓝 d) := tendsto_iff_comap.mpr (Ultrafilter.of_le _)
  choose P hP res gap using fun i : S => i.property
  have g (x y) : Tendsto (fun i => (P i).gap .trivial x y) (u : Filter S) (𝓝 (d x y)) := by
    simp only [gap]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim x) y
  have bd (x) : ∃ b, ∀ᶠ i in (u : Filter S), (P i).gap .trivial x o ≤ b := by
    obtain ⟨b, hb⟩ := exists_gt (d x o)
    exact ⟨b, (g x o).eventually (ge_mem_nhds hb)⟩
  obtain ⟨p, hp, plim⟩ := exists_ultralimit hP o bd
  refine ⟨p, hp, (isClosed_respects R).mem_of_tendsto plim (Eventually.of_forall res), ?_⟩
  intro x y
  exact tendsto_nhds_unique (tendsto_gap plim hp.toWeakLaw x y) (g x y)

theorem realizes_of_finite [Nonempty X]
    (h : ∀ (s : Finset X) [Nonempty (↥s)], R.Realizes (fun x y : s => d x y)) :
    R.Realizes d := by
  classical
  let o := Classical.arbitrary X
  let t (s : Finset X) := insert o s
  let f (s) (x) : t s := if m : x ∈ t s then ⟨x, m⟩ else ⟨o, Finset.mem_insert_self ..⟩
  have agree (x) : ∀ᶠ s in atTop, (f s x).val = x := by
    filter_upwards [eventually_ge_atTop ({x} : Finset X)] with s hs
    have hx : x ∈ t s := Finset.mem_insert_of_mem (hs (Finset.mem_singleton_self x))
    simp [f, hx]
  have lim : Tendsto (fun s x y => d (f s x) (f s y)) atTop (𝓝 d) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [agree x, agree y] with s hx hy
    rw [hx, hy]
  refine (isClosed_realizes R X).mem_of_tendsto lim (Eventually.of_forall fun s => ?_)
  have : Nonempty (↥(t s)) := ⟨f s o⟩
  exact (h (t s)).pull _

end Comparisons

end OAI.NumberTheory.Langlands.Tensor
