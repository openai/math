module

public import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Degree.UpperCompactness
import OAI.Yamabe.Degree.FamilyContinuity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

namespace OAI

/-!
# Families and links

Families reparameterize and satisfy locality in the parameter.
Construct the equivalence relation on valid data given by smooth links.
-/

set_option autoImplicit false

public section
noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {x : X} {i : ℤ}
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

section
variable {f : X → Y} {K K' : Set X} {o : OrientationField a f}

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedLocus.empty (a : AffineAction G X) (f : X → Y) : IsolatedLocus a f ∅ where
  stable := fun _ _ hx => hx.elim
  zero := fun _ hx => hx.elim
  free := fun _ hx => hx.elim
  compact := by rw [image_empty]; exact isCompact_empty
  isolated := fun _ hx => hx.elim

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedLocus.union (h : IsolatedLocus a f K) (h' : IsolatedLocus a f K') :
    IsolatedLocus a f (K ∪ K') where
  stable := fun g _ hx => Or.imp (fun hz => h.stable g hz) (fun hz => h'.stable g hz) hx
  zero x hx := hx.elim (h.zero x) (h'.zero x)
  free x hx := hx.elim (h.free x) (h'.free x)
  compact := by rw [image_union]; exact h.compact.union h'.compact
  isolated := by
    rintro x (hx | hx)
    · exact (h.isolated x hx).mono fun _ hy he => Or.inl (hy he)
    · exact (h'.isolated x hx).mono fun _ hy he => Or.inr (hy he)

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedLocus.const (h : IsolatedLocus a f K) (p : P) :
    IsolatedFamilyAt a (fun _ => f) (fun _ => K) p where
  toIsolatedLocus := h
  isol_joint x hx := (continuous_snd.tendsto (p, x)).eventually (h.isolated x hx)
  upper := UpperCompact.const _ h.compact

section

omit [CompleteSpace X] [CompleteSpace Y]

theorem OrientedEquation.soundAt (h : OrientedEquation a b f K o) (hx : x ∈ K) :
    FredholmDataAt a b f o 0 x := (h.sound x hx).self_of_nhds

theorem OrientedEquation.empty (ha : a.Regular) (hb : b.CompactDerivative)
    (he : Equivariant a b f)
    (o : OrientationField a f) : OrientedEquation a b f ∅ o :=
  ⟨IsolatedLocus.empty a f, ha, hb, he, fun _ hx => hx.elim⟩

theorem OrientedEquation.union (h : OrientedEquation a b f K o)
    (h' : OrientedEquation a b f K' o) :
    OrientedEquation a b f (K ∪ K') o :=
  ⟨h.toIsolatedLocus.union h'.toIsolatedLocus, h.aGood, h.bGood, h.equiv,
    fun x hx => hx.elim (h.sound x) (h'.sound x)⟩

theorem OrientedEquation.subset (h : OrientedEquation a b f K o) (h' : IsolatedLocus a f K')
    (he : K' ⊆ K) :
    OrientedEquation a b f K' o :=
  ⟨h', h.aGood, h.bGood, h.equiv, fun x hx => h.sound x (he hx)⟩

theorem FredholmDataAt.const (h : FredholmDataAt a b f o i x) (p : P) :
    FamilyDataAt a b (fun _ => f) (fun _ => o) i p x :=
  ⟨SmoothFamilyAt.const_param _ h.sm, h.fredholm, h.index, h.respects,
    h.plim.comp (continuous_snd.tendsto (p, x))⟩

theorem OrientedEquation.const (h : OrientedEquation a b f K o) (p : P) :
    OrientedFamilyAt a b (fun _ => f) (fun _ => K) (fun _ => o) p where
  toIsolatedFamilyAt := h.toIsolatedLocus.const p
  aGood := h.aGood
  bGood := h.bGood
  equiv := h.equiv
  sound x hx := ((continuous_snd.tendsto (p, x)).eventually (h.sound x hx)).mono
    fun _ hy => hy.const _

theorem OrientedEquation.smoothPath_const (h : OrientedEquation a b f K o) :
    SmoothPath a b (fun _ => f) (fun _ => K) (fun _ => o) where
  familyAt _ _ := Eventually.of_forall h.const
  smooth t _ x hx := ((continuous_snd.tendsto (t, x)).eventually (h.sound x hx)).mono
    fun z hz => hz.sm.comp z contDiffAt_snd

end

end

section
variable {f : P → X → Y} {K K' : P → Set X} {o : ∀ p, OrientationField a (f p)}
    {p : P} {q : Q} {r : Q → P}

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedFamilyAt.empty (a : AffineAction G X) (f : P → X → Y) (p : P) :
    IsolatedFamilyAt a f (fun _ => ∅) p where
  toIsolatedLocus := IsolatedLocus.empty _ _
  isol_joint _ hx := hx.elim
  upper := by
    simp only [image_empty]
    exact UpperCompact.const _ isCompact_empty

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedFamilyAt.union (h : IsolatedFamilyAt a f K p) (h' : IsolatedFamilyAt a f K' p) :
    IsolatedFamilyAt a f (fun q => K q ∪ K' q) p where
  toIsolatedLocus := h.toIsolatedLocus.union h'.toIsolatedLocus
  isol_joint := by
    rintro x (hx | hx)
    · exact (h.isol_joint x hx).mono fun _ hz he => Or.inl (hz he)
    · exact (h'.isol_joint x hx).mono fun _ hz he => Or.inr (hz he)
  upper := by
    simp only [image_union]
    exact h.upper.union h'.upper

omit [CompleteSpace X] [CompleteSpace Y] in
theorem OrientedFamilyAt.union (h : OrientedFamilyAt a b f K o p)
    (h' : OrientedFamilyAt a b f K' o p) :
    OrientedFamilyAt a b f (fun q => K q ∪ K' q) o p :=
  ⟨h.toIsolatedFamilyAt.union h'.toIsolatedFamilyAt, h.aGood, h.bGood, h.equiv,
    fun x hx => hx.elim (h.sound x) (h'.sound x)⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem OrientedFamilyAt.subset (h : OrientedFamilyAt a b f K o p)
    (h' : IsolatedFamilyAt a f K' p)
    (he : K' p ⊆ K p) :
    OrientedFamilyAt a b f K' o p :=
  ⟨h', h.aGood, h.bGood, h.equiv, fun x hx => h.sound x (he hx)⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem OrientedFamilyAt.soundAt (h : OrientedFamilyAt a b f K o p) (hx : x ∈ K p) :
    FamilyDataAt a b f o 0 p x := (h.sound x hx).self_of_nhds

omit [CompleteSpace X] [CompleteSpace Y] in
theorem FamilyDataAt.soundAt (h : FamilyDataAt a b f o i p x) :
    FredholmDataAt a b (f p) (o p) i x :=
  ⟨h.familyC.1, h.fredholm, h.index, h.respects,
    h.plim.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem OrientedFamilyAt.valid (h : OrientedFamilyAt a b f K o p) :
    OrientedEquation a b (f p) (K p) (o p) := by
  refine ⟨h.toIsolatedLocus, h.aGood, h.bGood, h.equiv, fun x hx => ?_⟩
  have ht : Tendsto (Prod.mk p) (𝓝 x) (𝓝 (p,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually (h.sound x hx)).mono fun _ hy => hy.soundAt

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem prod_cont (hr : ContinuousAt r q) (x : X) :
    Tendsto (fun z : Q × X => (r z.1, z.2)) (𝓝 (q,x)) (𝓝 (r q,x)) :=
  (hr.comp continuousAt_fst).prodMk_nhds continuousAt_snd

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace X] in
theorem IsolatedFamilyAt.comp (h : IsolatedFamilyAt a f K (r q)) (hr : ContinuousAt r q) :
    IsolatedFamilyAt a (fun t => f (r t)) (fun t => K (r t)) q :=
  ⟨h.toIsolatedLocus, fun x hx => (prod_cont hr x).eventually (h.isol_joint x hx),
    h.upper.comp hr⟩

omit [CompleteSpace Y] [CompleteSpace X] in
theorem FamilyDataAt.comp (h : FamilyDataAt a b f o i (r q) x) (hr : ContinuousAt r q) :
    FamilyDataAt a b (fun t => f (r t)) (fun t => o (r t)) i q x :=
  ⟨h.familyC.comp_param hr, h.fredholm, h.index, h.respects,
    h.plim.comp (prod_cont hr x)⟩

omit [CompleteSpace Y] [CompleteSpace X] in
theorem OrientedFamilyAt.comp_of_eventually_continuousAt (h : OrientedFamilyAt a b f K o (r q))
    (hr : ∀ᶠ z in 𝓝 q, ContinuousAt r z) :
    OrientedFamilyAt a b (fun t => f (r t)) (fun t => K (r t)) (fun t => o (r t)) q := by
  have hrq := hr.self_of_nhds
  refine ⟨h.toIsolatedFamilyAt.comp hrq, h.aGood, h.bGood, h.equiv, fun x hx => ?_⟩
  filter_upwards [(continuous_fst.tendsto (q,x)).eventually hr,
    (prod_cont hrq x).eventually (h.sound x hx)] with z hrz hz
  exact hz.comp hrz

omit [CompleteSpace Y] [CompleteSpace X] in
theorem OrientedFamilyAt.comp (h : OrientedFamilyAt a b f K o (r q)) (hr : Continuous r) :
    OrientedFamilyAt a b (fun t => f (r t)) (fun t => K (r t)) (fun t => o (r t)) q :=
  h.comp_of_eventually_continuousAt (Eventually.of_forall fun _ => hr.continuousAt)

end

section Locality

variable {d e : P → DegreeData a Y} {p : P}

omit [CompleteSpace X] in
private theorem germs_joint (he : d =ᶠ[𝓝 p] e) (x : X) :
    ∀ᶠ z : P × X in 𝓝 (p,x), d z.1 = e z.1 :=
  (continuous_fst.tendsto (p,x)).eventually he

omit [CompleteSpace X] in
private theorem germs_sound
    (h : FamilyDataAt a b (fun q => (d q).f) (fun q => (d q).orientation) i p x)
    (he : d =ᶠ[𝓝 p] e) :
    FamilyDataAt a b (fun q => (e q).f) (fun q => (e q).orientation) i p x := by
  have hep := he.self_of_nhds
  have hev := germs_joint he x
  constructor
  · apply h.familyC.congr
    filter_upwards [hev] with z hz
    exact congrArg (fun r => r.f z.2) hz
  · rw [← hep]; exact h.fredholm
  · rw [← hep]; exact h.index
  · rw [← hep]; exact h.respects
  rw [← hep]
  refine ⟨h.plim.admissible, ?_, h.plim.tends.congr' ?_, ?_⟩
  · filter_upwards [hev, h.plim.eventually_admissible] with z hz hg
    rwa [← hz]
  · exact hev.mono fun z hz => congrArg (fun r => linearization a r.f z.2) hz
  · filter_upwards [hev, h.plim.agrees] with z hz ha
    rwa [← hz]

omit [CompleteSpace X] in
private theorem germs_family
    (h : OrientedFamilyAt a b (fun q => (d q).f) (fun q => (d q).isolatedSet) (fun q => (d q).orientation) p)
    (he : d =ᶠ[𝓝 p] e) :
    OrientedFamilyAt a b (fun q => (e q).f) (fun q => (e q).isolatedSet) (fun q => (e q).orientation) p := by
  have hep := he.self_of_nhds
  refine ⟨⟨?_, ?_, ?_⟩, h.aGood, h.bGood, ?_, ?_⟩
  · rw [← hep]; exact h.toIsolatedLocus
  · rw [← hep]
    intro x hx
    filter_upwards [germs_joint he x, h.isol_joint x hx] with z hz hi
    rwa [← hz]
  · exact h.upper.congr (he.mono fun _ hq => congrArg (fun r => a.orbitProjection '' r.isolatedSet) hq)
  · rw [← hep]; exact h.equiv
  · rw [← hep]
    intro x hx
    filter_upwards [(continuous_fst.tendsto (p,x)).eventually he.eventuallyEq_nhds,
      h.sound x hx] with z hz hs
    exact germs_sound hs hz

variable {f : P → X → Y} {K K' : P → Set X} {o : ∀ p, OrientationField a (f p)}

omit [CompleteSpace X] in
theorem OrientedFamilyAt.congr {f' : P → X → Y} {o' : ∀ q, OrientationField a (f' q)}
    (h : OrientedFamilyAt a b f K o p)
    (he : ∀ᶠ q in 𝓝 p,
      (⟨f q, K q, o q⟩ : DegreeData a Y) = ⟨f' q, K' q, o' q⟩) :
    OrientedFamilyAt a b f' K' o' p :=
  germs_family (d := fun q => ⟨f q, K q, o q⟩)
    (e := fun q => ⟨f' q, K' q, o' q⟩) h he

end Locality

section
variable {f : ℝ → X → Y} {K : ℝ → Set X} {o : ∀ t, OrientationField a (f t)}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem SmoothPath.fam (h : SmoothPath a b f K o) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    OrientedFamilyAt a b f K o t := (h.familyAt t ht).self_of_nhds

omit [CompleteSpace X] in
theorem SmoothPath.linked (h : SmoothPath a b f K o) :
    HomotopicData a b ⟨f 0, K 0, o 0⟩ ⟨f 1, K 1, o 1⟩ :=
  ⟨fun t => ⟨f t, K t, o t⟩, rfl, rfl, h⟩

end

section Concatenation

variable {d e : ℝ → DegreeData a Y} {t : ℝ}

private abbrev SmoothAtParameter (b : SmoothRepresentation G Y) (d : ℝ → DegreeData a Y)
    (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, OrientedFamilyAt a b (fun u => (d u).f) (fun u => (d u).isolatedSet) (fun u => (d u).orientation) s) ∧
    ∀ x ∈ (d t).isolatedSet, ∀ᶠ z in 𝓝 (t,x),
      ContDiffAt ℝ ∞ (fun w : ℝ × X => (d w.1).f w.2) z

omit [CompleteSpace X] in
private theorem step_iff (d : ℝ → DegreeData a Y) :
    SmoothPath a b (fun u => (d u).f) (fun u => (d u).isolatedSet) (fun u => (d u).orientation) ↔
      ∀ s ∈ Icc (0 : ℝ) 1, SmoothAtParameter b d s :=
  ⟨fun h s hs => ⟨h.familyAt s hs, h.smooth s hs⟩,
    fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩⟩

omit [CompleteSpace X] in
private theorem SmoothAtParameter.comp {r : ℝ → ℝ}
    (h : SmoothAtParameter b d (r t)) (hr : ContDiff ℝ ∞ r) :
    SmoothAtParameter b (fun s => d (r s)) t := by
  constructor
  · exact ((hr.continuous.tendsto t).eventually h.1).mono fun _ hs =>
      hs.comp hr.continuous
  intro x hx
  filter_upwards [(prod_cont hr.continuous.continuousAt x).eventually (h.2 x hx)]
    with z hz
  exact hz.comp z ((hr.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)

omit [CompleteSpace X] in
private theorem SmoothAtParameter.congr (h : SmoothAtParameter b d t)
    (he : d =ᶠ[𝓝 t] e) : SmoothAtParameter b e t := by
  constructor
  · filter_upwards [h.1, he.eventuallyEq_nhds] with s hs hs'
    exact germs_family hs hs'
  rw [← he.self_of_nhds]
  intro x hx
  filter_upwards [h.2 x hx, (germs_joint he x).eventually_nhds] with z hz hz'
  apply hz.congr_of_eventuallyEq
  exact hz'.mono fun w hw => congrArg (fun r => r.f w.2) hw.symm

end Concatenation

section Links
variable {d e k : DegreeData a Y}

omit [CompleteSpace X] in
theorem HomotopicData.valid_left (h : HomotopicData a b d e) :
    OrientedEquation a b d.f d.isolatedSet d.orientation := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  exact (hp.fam (left_mem_Icc.mpr zero_le_one)).valid

omit [CompleteSpace X] in
theorem HomotopicData.valid_right (h : HomotopicData a b d e) :
    OrientedEquation a b e.f e.isolatedSet e.orientation := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  exact (hp.fam (right_mem_Icc.mpr zero_le_one)).valid

omit [CompleteSpace X] in
theorem HomotopicData.refl (h : OrientedEquation a b d.f d.isolatedSet d.orientation) :
    HomotopicData a b d d := h.smoothPath_const.linked

omit [CompleteSpace X] in
theorem HomotopicData.symm (h : HomotopicData a b d e) : HomotopicData a b e d := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  refine ⟨fun t => p (1 - t), congrArg p (sub_zero 1), congrArg p (sub_self 1), ?_⟩
  apply (step_iff (fun t => p (1 - t))).2
  intro t ht
  apply SmoothAtParameter.comp (r := fun t => 1 - t) _ (contDiff_const.sub contDiff_id)
  exact (step_iff p).1 hp _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

omit [CompleteSpace X] in
theorem HomotopicData.trans (h : HomotopicData a b d e) (h' : HomotopicData a b e k) :
    HomotopicData a b d k := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  obtain ⟨q, hq0, rfl, hq⟩ := h'
  -- Traverse first path on [0,1/3], second on [2/3,1].
  let l := fun t : ℝ => Real.smoothTransition (3*t)
  let r := fun t : ℝ => Real.smoothTransition (3*t - 2)
  have lc : ContDiff ℝ ∞ l :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have rc : ContDiff ℝ ∞ r :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have mem (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let c := fun t => if t ≤ 1/2 then p (l t) else q (r t)
  have l0 : l 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have r1 : r 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have cl (t : ℝ) (ht : t < 2/3) : c t = p (l t) := by
    by_cases h : t ≤ 1/2
    · exact ite_eq_left h
    have le : l t = 1 := Real.smoothTransition.one_of_one_le (by linarith only [h])
    have re : r t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [ht])
    dsimp [c]
    rw [ite_eq_right h, re, le, hq0]
  have cr (t : ℝ) (ht : 1/2 < t) : c t = q (r t) := ite_eq_right (not_le.mpr ht)
  refine ⟨c, by rw [cl 0 (by norm_num), l0], by rw [cr 1 (by norm_num), r1], ?_⟩
  apply (step_iff c).2
  intro t _
  rcases le_or_gt t (1/2) with ht | ht
  · have ht' : t < 2/3 := ht.trans_lt (by norm_num)
    have hl := (step_iff p).1 hp (l t) (mem _)
    apply (hl.comp lc).congr
    filter_upwards [gt_mem_nhds ht'] with s hs using (cl s hs).symm
  · have hr := (step_iff q).1 hq (r t) (mem _)
    apply (hr.comp rc).congr
    filter_upwards [lt_mem_nhds ht] with s hs using (cr s hs).symm

end Links

section IslandTopology

variable {f : X → Y} {K L : Set X}

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem isolatedLocus_q_image (h : IsolatedLocus a f K) :
    a.orbitProjection x ∈ a.orbitProjection '' K ↔ x ∈ K := by
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  obtain ⟨g, rfl⟩ := a.q_eq_q.mp he
  exact h.stable g hy

/- No equivariance of f is needed to test membership on another isolated solution set. -/
omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
private theorem test_open (h : IsolatedLocus a f K) (h' : IsolatedLocus a f L) :
    ∃ U : Set a.OrbitSpace, IsOpen U ∧ ∀ x ∈ L, (a.orbitProjection x ∈ U ↔ x ∈ K) := by
  let S := {x | f x = 0 → x ∈ K}
  refine ⟨a.orbitProjection '' interior S, a.isOpenMap_q _ isOpen_interior, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, he⟩
    have hyL : y ∈ L := (isolatedLocus_q_image h').1 ⟨x, hx, he.symm⟩
    have hyS : y ∈ S := interior_subset hy
    exact (isolatedLocus_q_image h).1 ⟨y, hyS (h'.zero y hyL), he⟩
  · exact fun hxK => ⟨x, mem_interior_iff_mem_nhds.mpr (h.isolated x hxK), rfl⟩

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem finite_isolatedLocus_cover (h : IsolatedLocus a f K) {ι : Type*} (s : ι → Set X)
    (hv : ∀ i, IsolatedLocus a f (s i)) (hc : K ⊆ ⋃ i, s i) :
    ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, s i := by
  choose U ho ht using fun i => test_open (hv i) h
  have he : a.orbitProjection '' K ⊆ ⋃ i, U i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion.mpr ⟨i, (ht i x hx).2 hi⟩
  obtain ⟨t, hc'⟩ := h.compact.elim_finite_subcover U ho he
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (hc' ⟨x, hx, rfl⟩)
  exact mem_iUnion₂.mpr ⟨i, hi, (ht i x hx).1 hx'⟩

variable [T2Space a.OrbitSpace]

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem isolatedLocus_closed_T2 (h : IsolatedLocus a f K) : IsClosed K := by
  have he : a.orbitProjection ⁻¹' (a.orbitProjection '' K) = K := Set.ext fun _ => isolatedLocus_q_image h
  exact he ▸ h.compact.isClosed.preimage a.continuous_q

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem isolatedLocus_inter_T2 (h : IsolatedLocus a f K) (h' : IsolatedLocus a f L) :
    IsolatedLocus a f (K ∩ L) where
  stable := fun g _ hx => ⟨h.stable g hx.1, h'.stable g hx.2⟩
  zero := fun x hx => h.zero x hx.1
  free := fun x hx => h.free x hx.1
  compact := by
    have he : a.orbitProjection '' (K ∩ L) = a.orbitProjection '' K ∩ a.orbitProjection '' L := by
      apply Subset.antisymm (image_inter_subset ..)
      rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨x, ⟨hx, (isolatedLocus_q_image h').1 hx'⟩, rfl⟩
    rw [he]
    exact h.compact.inter h'.compact
  isolated x hx := by
    filter_upwards [h.isolated x hx.1, h'.isolated x hx.2] with y hy hy' using
      fun he => ⟨hy he, hy' he⟩

omit [LieGroup G] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem isolatedLocus_diff_T2 (h : IsolatedLocus a f K) (h' : IsolatedLocus a f L) :
    IsolatedLocus a f (K \ L) where
  stable := fun g x hx =>
    ⟨h.stable g hx.1, fun hg => hx.2 ((isolatedLocus_q_image h').1 ⟨_, hg, a.q_act g x⟩)⟩
  zero := fun x hx => h.zero x hx.1
  free := fun x hx => h.free x hx.1
  compact := by
    obtain ⟨U, ho, ht⟩ := test_open h' h
    have he : a.orbitProjection '' (K \ L) = (a.orbitProjection '' K) \ U := by
      apply Subset.antisymm
      · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (ht x hx).not.mpr hx'⟩
      · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
        exact ⟨x, ⟨hx, (ht x hx).not.mp hx'⟩, rfl⟩
    rw [he]
    exact h.compact.diff ho
  isolated x hx := by
    have hc : Lᶜ ∈ 𝓝 x := (isolatedLocus_closed_T2 h').isOpen_compl.mem_nhds hx.2
    filter_upwards [h.isolated x hx.1, hc] with y hy hy' using fun he => ⟨hy he, hy'⟩

end IslandTopology

end Yamabe.Degree

end

end

end OAI
