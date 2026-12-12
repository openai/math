module

public import OAI.NumberTheory.Vojta.Geometry.Counting.Model
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated
import OAI.NumberTheory.Vojta.Noetherian

/-!
# The counting function

Relate contact on models with membership of a center at moving
places. This yields the comparison results, including invariance
up to O(1) under change of model (and of S).
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
open CategoryTheory AlgebraicGeometry NumberField TopologicalSpace Filter Topology
open OAI.NumberTheory.Transcendence Arith
open scoped Classical

namespace ReductionModel

section Local
variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}

def Reduces (x : X.pt F) (v : Place F) (d : X) : Prop :=
  ∃ (w : FinPlace F), v = .fin w ∧
    ∃ y : X.pt (finRing w), y.map (finRing w).subtype = x ∧ y.support = d

lemma Reduces.specializes {x : X.pt F} {v : Place F} {d : X} (h : Reduces x v d) :
    x.support ⤳ d := by
  obtain ⟨_, _, _, rfl, rfl⟩ := h
  exact Scheme.pt.specializes_support_map ..

lemma Reduces.eval {x : X.pt F} {v : Place F} {d : X} (h : Reduces x v d)
    {s : X.Raw} (hs : X.RegAt d s) :
    v.abv (x.eval s) ≤ 1 ∧ (IsUnit (s d) ↔ 1 ≤ v.abv (x.eval s)) := by
  obtain ⟨w, rfl, y, rfl, rfl⟩ := h
  rw [Scheme.pt.eval_map_of_reg _ _ _ hs]
  refine ⟨(mem_finRing ..).mp (y.eval s).property, ?_⟩
  exact (isUnit_map_iff y.evalOs _).symm.trans (val_unit w (y.eval s))

end Local

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}
variable {I : Type} {u : Ultrafilter I}

lemma patch [NoetherianSpace X] {d : I → X} {c : X}
    (lim : Spectral.IsLimit (u.map d) c) {s : Set X} (hs : IsOpen s) :
    ∀ᶠ i in u, c ∈ s ↔ d i ∈ s := by
  have e : c ∈ s ↔ ∀ᶠ i in u, d i ∈ s :=
    lim hs (NoetherianSpace.isCompact _)
  by_cases h : c ∈ s
  · exact (e.mp h).mono fun _ hi => iff_of_true h hi
  · have := mt e.mpr h
    exact (Ultrafilter.eventually_not.mpr this).mono fun _ hi => iff_of_false h hi

section Moving
variable {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

/-- At moving places a constructible limit of reductions gives a center. -/
lemma center_limit [NoetherianSpace X] {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
    (mv : Tendsto (fun i => (v i).base) u cofinite)
    {d : I → X} (h : ∀ᶠ i in u, Reduces (x i) (v i) (d i))
    {c : X} (lim : Spectral.IsLimit (u.map d) c) :
    IsCenter u x v c := by
  have lim' : Tendsto d u (𝓝 c) := lim.le_nhds
  constructor
  · rw [tendsto_nhds]
    intro s hs hc
    filter_upwards [h, lim'.eventually (hs.mem_nhds hc)] with i hi he
    exact hi.specializes.mem_open hs he
  · intro s hs
    refine ⟨0, ?_⟩
    filter_upwards [h, lim'.eventually hs.eventually] with i hi he
    rw [Finsupp.coe_zero, Pi.zero_apply, Real.exp_zero]
    exact (hi.eval he).1
  · intro s hs
    have ev : ∀ᶠ i in u, IsUnit (s c) ↔ 1 ≤ (v i).abv ((x i).eval s) := by
      filter_upwards [h, lim'.eventually hs.eventually, patch lim (X.unitOpen s).isOpen]
        with i hi he hp
      rw [← (hi.eval he).2, ← hs.mem_unitOpen, ← he.mem_unitOpen]
      exact hp
    constructor
    · intro hu
      exact ⟨0, ev.mono fun _ he => by simpa using he.mp hu⟩
    · rintro ⟨C, hC⟩
      have : ∀ᶠ b in cofinite, C b = 0 := C.hasFiniteSupport
      obtain ⟨i, he, hi, hz⟩ := (ev.and (hC.and (mv.eventually this))).exists
      rw [hz, neg_zero, Real.exp_zero] at hi
      exact he.mpr hi

lemma eventually_good (M : ReductionModel π) (x : ∀ i, X.pt (F i))
    {v : ∀ i, Place (F i)} (mv : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, ∃ w, v i = .fin w ∧ w.comap (π.pt (x i)).toRingHom ∉ M.S := by
  let f := fun w : FinPlace K => some w.resPrime
  have h := (M.S.finite_toSet.image f).insert none
  filter_upwards [mv.eventually h.eventually_cofinite_notMem] with i hi
  cases e : v i with
  | inf _ =>
    exact False.elim (hi (by rw [e, Place.base_inf]; exact Set.mem_insert _ _))
  | fin w =>
    refine ⟨w, rfl, fun hw => hi (Set.mem_insert_of_mem _ ⟨_, hw, ?_⟩)⟩
    simp [e, f]

lemma noetherian (M : ReductionModel π) : AlgebraicGeometry.IsNoetherian M.Y := by
  have := countingBase_finiteType M.S
  have := Algebra.FiniteType.isNoetherianRing ℤ (countingBase M.S)
  exact isNoetherian_of_finiteType M.model

/-- Test model contact via a center by identifying the limit of reductions. -/
lemma center (cs : CenterSpec) (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)} {c : X} (hc : IsCenter u x v c)
    (mv : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, ∀ w, v i = .fin w → (M.contact D (x i) w ↔ c ∈ D) := by
  have := M.noetherian
  have := sep_of_sep M.model
  have good := M.eventually_good x mv
  have ev : ∀ᶠ i in u, ∃ d, Reduces (M.j.pt (x i)) (v i) d := by
    refine good.mono ?_
    rintro i ⟨w, e, hw⟩
    obtain ⟨y, hy, -⟩ := M.extension (x i) hw
    exact ⟨_, w, e, y, hy, rfl⟩
  obtain ⟨d, hd⟩ := ev.choice
  have : SpectralSpace M.Y := ⟨⟩
  have lim := Spectral.isLimit_lim (u.map d)
  rw [cs.unique (center_limit mv hd lim) (hc.map M.j)] at lim
  have test := patch lim (s := (M.boundary D)ᶜ) isClosed_closure.isOpen_compl
  filter_upwards [good, hd, test] with i hi h t w e
  obtain ⟨w', e', hw⟩ := hi
  cases Place.fin.inj (e.symm.trans e')
  obtain ⟨w', e', y, hy, hy'⟩ := h
  cases Place.fin.inj (e.symm.trans e')
  rw [M.contact_iff D _ hw y hy, hy', ← not_iff_not.mp t]
  exact Set.ext_iff.mp (M.preimage_boundary D hD) c

end Moving

variable {F : Type} [Field F] [NumberField F]

lemma center_constant (cs : CenterSpec) (u : Ultrafilter I) (x : X.pt F) (v : I → Place F) :
    IsCenter u (fun _ => x) v x.support := by
  obtain ⟨c, hc⟩ := cs.exists_center (𝟙 (Sp F)) u (fun _ => ⟨𝟙 _⟩) v
  have := hc.map x.hom
  have eq : x.hom.pt ⟨𝟙 _⟩ = x := Scheme.pt.ext (Category.id_comp _)
  rwa [eq, show c = IsLocalRing.closedPoint F from Subsingleton.elim _ _] at this

lemma tendsto_base : Tendsto (Place.base (K := F)) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton (Place.finite_base F)

lemma finite_contact (cs : CenterSpec) (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    (x : X.pt F) (hx : x.support ∉ D) : {w | M.contact D x w}.Finite := by
  suffices {w | M.contact D x w}ᶜ ∈ cofinite by simpa [mem_cofinite]
  rw [mem_iff_ultrafilter]
  intro u hu
  have inj : Function.Injective (Place.fin (K := F)) := fun _ _ => Place.fin.inj
  have mv : Tendsto (fun w => (Place.fin w).base) u cofinite :=
    tendsto_base.comp (inj.tendsto_cofinite.mono_left hu)
  exact (M.center cs hD (center_constant cs u x _) mv).mono fun w hw h => hx ((hw w rfl).mp h)

lemma finite_local (cs : CenterSpec) (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    (x : X.pt F) (hx : x.support ∉ D) :
    Function.HasFiniteSupport (M.localCount D x) := by
  refine ((M.finite_contact cs hD x hx).image Place.fin).subset ?_
  intro v hv
  cases v with
  | inf _ => exact (hv rfl).elim
  | fin w => exact ⟨w, of_not_not fun hn => hv (ite_eq_right hn), rfl⟩

variable {Y : Scheme.{0}} {q : Y ⟶ Sp K}

def cap : Option Nat.Primes → ℝ
 | none => 0
 | some p => Real.log p.val

lemma le_cap (M : ReductionModel π) (D : Set X) (x : X.pt F) (v : Place F) :
    M.localCount D x v ≤ cap v.base := by
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    have e := le_self_pow₀ w.one_lt_step.le w.e_pos.ne'
    rw [w.step_pow_e] at e
    simp only [localCount, Place.base_fin, cap]
    split
    · exact Real.log_le_log w.step_pos e
    · exact Real.log_nonneg (w.one_lt_step.le.trans e)

lemma count_sub_le {M : ReductionModel π} {N : ReductionModel q}
    {D : Set X} {E : Set Y} {x : X.pt F} {y : Y.pt F}
    (hx : Function.HasFiniteSupport (M.localCount D x))
    (hy : Function.HasFiniteSupport (N.localCount E y))
    {s : Set (Option Nat.Primes)} (hs : s.Finite)
    (h : ∀ v : Place F, v.base ∉ s → M.localCount D x v = N.localCount E y v) :
    M.count D x - N.count E y ≤ ∑ᶠ b, s.indicator cap b := by
  have hs' : (Function.support (s.indicator cap)).Finite :=
    hs.subset fun _ hb => of_not_not fun h => hb (Set.indicator_of_notMem h _)
  rw [count_eq_mean, count_eq_mean]
  refine PlaceBound.weighted_sub_le (Finsupp.ofSupportFinite _ hs') hx hy fun v => ?_
  rw [Finsupp.ofSupportFinite_coe]
  by_cases hv : v.base ∈ s
  · rw [Set.indicator_of_mem hv]
    exact (sub_le_self _ (N.localCount_nonneg E y v)).trans (M.le_cap ..)
  · rw [Set.indicator_of_notMem hv, h v hv, sub_self]

/-- For the given models, D, and morphism, only finitely many rational places
admit any failure of comparison
(or we get disagreement at moving places, impossible by center comparison). -/
lemma finite_bad (cs : CenterSpec) (M : ReductionModel π) (N : ReductionModel q)
    (f : Y ⟶ X) {D : Set X} (hD : IsClosed D) :
    {b | ∃ (F : Type) (_ : Field F) (_ : NumberField F) (y : Y.pt F) (v : Place F),
      v.base = b ∧ M.localCount D (f.pt y) v ≠ N.localCount (f ⁻¹' D) y v}.Finite := by
  generalize hs : Set.ofPred _ = s
  by_contra hi
  have : Infinite s := Set.infinite_coe_iff.mpr hi
  choose F ff nf y v hv bad using (fun b : s => (Set.ext_iff.mp hs b).mpr b.property)
  let u := Ultrafilter.of (cofinite (α := s))
  have mv : Tendsto (fun b => (v b).base) u cofinite := by
    simp_rw [hv]
    exact Subtype.val_injective.tendsto_cofinite.mono_left (Ultrafilter.of_le _)
  have : IsProper q :=
    MorphismProperty.of_isPullback (P := @IsProper) N.pb N.proper
  obtain ⟨c, hc⟩ := cs.exists_center q u y v
  obtain ⟨b, hb, hb'⟩ := ((M.center cs hD (hc.map f) mv).and
    (N.center cs (hD.preimage f.continuous) hc mv)).exists
  apply bad b
  cases e : v b with
  | inf _ => rfl
  | fin w =>
    simp only [localCount, hb w e, hb' w e, Set.mem_preimage]

lemma pull (cs : CenterSpec) (M : ReductionModel π) (N : ReductionModel q)
    (f : Y ⟶ X) {D : Set X} (hD : IsClosed D) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : Y.pt F),
      f y.support ∉ D → |N.count (f ⁻¹' D) y - M.count D (f.pt y)| ≤ C := by
  have hs := finite_bad cs M N f hD
  set s := Set.ofPred _
  refine ⟨∑ᶠ b, s.indicator cap b, ?_⟩
  intro F _ _ y hy
  have h (v : Place F) (hv : v.base ∉ s) :
      M.localCount D (f.pt y) v = N.localCount (f ⁻¹' D) y v :=
    of_not_not fun ne => hv ⟨F, inferInstance, inferInstance, y, v, rfl, ne⟩
  have hy' := N.finite_local cs (hD.preimage f.continuous) y hy
  have hx' := M.finite_local cs hD (f.pt y) hy
  exact abs_sub_le_iff.mpr
    ⟨count_sub_le hy' hx' hs (fun v hv => (h v hv).symm), count_sub_le hx' hy' hs h⟩

end ReductionModel

public theorem countSpec_of_centers (cs : CenterSpec) : CountSpec where
  model π _ _ S := by
    obtain ⟨M, h, -⟩ := countCertificate.strict_model π S
    exact ⟨M, h⟩
  finite_contact := fun M _ hD => M.finite_contact cs hD
  finite_local := fun M _ hD => M.finite_local cs hD
  center := fun M _ hD => M.center cs hD
  pull := ReductionModel.pull cs

end OAI.NumberTheory.Vojta.Geometry
