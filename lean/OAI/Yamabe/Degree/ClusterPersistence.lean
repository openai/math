module

public import OAI.Yamabe.Degree.OrbitCompactness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Gauge.PairSegments
import OAI.Analysis.Fredholm.CompactOperators
import OAI.Yamabe.Manifolds.ImplicitFunction

namespace OAI

/-! # Persistence of isolated clusters -/

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

/-!
## Isolating tubes

A topological lemma used to perturb compact isolated clusters despite uncontrolled
noncompactness elsewhere. If solutions have a local compactness property, an isolated
compact cluster extends (uniquely as a germ) to such a cluster at nearby parameters,
with upper semicontinuity jointly. We do this also for externally-parametrized clusters,
e.g., when perturbing a path of equations.
-/

namespace Yamabe.Degree.Tube

variable {P T X : Type*} [TopologicalSpace P] [TopologicalSpace T] [TopologicalSpace X]

/-- All solutions in a neighborhood are in the given cluster. -/
def Capture (z k : P → Set X) (p : P) (x : X) : Prop :=
  ∀ᶠ w in 𝓝 (p,x), w.2 ∈ z w.1 → w.2 ∈ k w.1

/-- An upper-compact isolated cluster at one parameter. -/
def Cluster (z k : P → Set X) (p : P) : Prop :=
  k p ⊆ z p ∧ UpperCompact k p ∧ ∀ x ∈ k p, Capture z k p x

/-- A local compactness property: there exist arbitrarily small neighborhoods in which
all solutions belong to a controlled upper-compact cluster. This cluster need not be
isolated! -/
def Tight (z : P → Set X) (p : P) (x : X) : Prop :=
  ∀ s ∈ 𝓝 x, ∃ k, k p ⊆ s ∧ Capture z k p x ∧
    ∀ᶠ q in 𝓝 p, k q ⊆ z q ∧ UpperCompact k q

theorem Capture.mono {p : P} {z k l : P → Set X} {x : X}
    (h : Capture z k p x) (hkl : ∀ᶠ q in 𝓝 p, k q ⊆ l q) :
    Capture z l p x := by
  filter_upwards [h, continuousAt_fst.eventually hkl] with w hw hw'
  exact fun hm => hw' (hw hm)

theorem Cluster.congr {p : P} {z k l : P → Set X}
    (h : Cluster z k p) (he : k =ᶠ[𝓝 p] l) : Cluster z l p := by
  refine ⟨he.self_of_nhds ▸ h.1, h.2.1.congr he, fun x hx => ?_⟩
  rw [← he.self_of_nhds] at hx
  exact (h.2.2 x hx).mono (he.mono fun _ e => e.subset)

theorem exists_closed [T2Space T] {s : Set T} {t : T} {r : T → Prop}
    (hs : IsCompact s) (hr : ∀ᶠ u in 𝓝 t, r u) :
    ∃ C ∈ 𝓝 t, IsClosed C ∧ ∀ u ∈ s, u ∈ C → r u := by
  obtain ⟨U,hUr,hU,ht⟩ := mem_nhds_iff.mp hr
  have hn : t ∉ s ∩ Uᶜ := fun h => h.2 ht
  obtain ⟨V,W,hV,hW,hsV,htW,hd⟩ :=
    (hs.inter_right hU.isClosed_compl).separation_of_notMem hn
  refine ⟨Vᶜ, mem_of_superset (hW.mem_nhds htW) hd.symm.subset_compl_right,
    hV.isClosed_compl, fun u hus hu => hUr ?_⟩
  by_contra hx
  exact hu (hsV ⟨hus,hx⟩)

variable [T2Space T]
  {p : P} {z : P × T → Set X} {s : Set T} {k : T → Set X}

/-- Candidate controlled subfamilies, to union. -/
def Carrier (z : P × T → Set X) (p : P) (s : Set T) (k : T → Set X)
    (c : P × T → Set X) : Prop :=
  ∀ t ∈ s, (∀ᶠ u in 𝓝 t, c (p,u) ⊆ k u) ∧
    ∀ᶠ q in 𝓝 (p,t), c q ⊆ z q ∧ UpperCompact c q

theorem exists_carrier (hs : IsCompact s) {t : T} {x : X}
    (ht : Tight z (p,t) x)
    (h : Capture (fun u => z (p,u)) k t x) :
    ∃ c, Carrier z p s k c ∧ Capture z c (p,t) x := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨c,hc,hcap,hprop⟩ := ht (interior V) (interior_mem_nhds.mpr hV)
  have hlift : ContinuousAt (fun u => (p,u)) t := continuousAt_const.prodMk_nhds continuousAt_id
  have hk : ∀ᶠ u in 𝓝 t, c (p,u) ⊆ k u := by
    filter_upwards [hlift.eventually (hprop.self_of_nhds.2.2 _ isOpen_interior hc),
      hU, hlift.eventually hprop] with u hu huU hu'
    intro y hy
    exact hUV (show (u,y) ∈ U ×ˢ V from ⟨huU,interior_subset (hu hy)⟩) (hu'.1 hy)
  -- Trim in t to avoid any requirement outside the neighborhood of control.
  obtain ⟨C,htC,hC,hsub⟩ := exists_closed hs <|
    hk.eventually_nhds.and (hlift.eventually hprop.eventually_nhds)
  let d := fun q => c q ∩ {_x | q.2 ∈ C}
  refine ⟨d, ?_, hcap.mono ?_⟩
  · intro u hu
    by_cases huC : u ∈ C
    · obtain ⟨hk',hp'⟩ := hsub u hu huC
      refine ⟨hk'.mono fun _ hz => inter_subset_left.trans hz, ?_⟩
      filter_upwards [hp'] with q hq
      exact ⟨inter_subset_left.trans hq.1, hq.2.inter (fun y _ hn =>
        (show ContinuousAt (fun w : (P × T) × X => w.1.2) (q,y) from
          continuousAt_fst.snd).eventually (hC.isOpen_compl.mem_nhds hn))⟩
    · have he : d =ᶠ[𝓝 (p,u)] fun _ => ∅ := by
        filter_upwards [continuousAt_snd.eventually (hC.isOpen_compl.mem_nhds huC)] with q hq
        exact eq_empty_of_forall_notMem fun _ hm => hq hm.2
      refine ⟨?_, ?_⟩
      · filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually he] with v hv
        exact hv.subset.trans (empty_subset _)
      · filter_upwards [he.eventuallyEq_nhds] with q hq
        exact ⟨hq.self_of_nhds.subset.trans (empty_subset _),
          (UpperCompact.const _ isCompact_empty).congr hq.symm⟩
  · filter_upwards [continuousAt_snd.eventually htC] with q hq using fun _ hm => ⟨hm,hq⟩

theorem carrier_all (hs : IsCompact s)
    (hk : ∀ t ∈ s, Cluster (fun u => z (p,u)) k t)
    (ht : ∀ t ∈ s, ∀ x ∈ k t, Tight z (p,t) x) :
    ∃ c, Carrier z p s k c ∧ ∀ t ∈ s, ∀ x ∈ k t, Capture z c (p,t) x := by
  have hc := UpperCompact.compact_graph hs fun t htu => (hk t htu).2.1
  let I := {c // Carrier z p s k c}
  have : Nonempty I := ⟨⟨fun _ => ∅, fun _ _ => ⟨Eventually.of_forall (fun _ => empty_subset _),
    Eventually.of_forall (fun _ => ⟨empty_subset _,UpperCompact.const _ isCompact_empty⟩)⟩⟩⟩
  let U (c : I) := {w : T × X | Capture z c.1 (p,w.1) w.2}
  have ho (c : I) : IsOpen (U c) := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hlift : ContinuousAt (fun v : T × X => ((p,v.1),v.2)) w :=
      (continuousAt_const.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
    exact hlift.eventually (eventually_eventually_nhds.mpr hw)
  have hd : Directed (· ⊆ ·) U := by
    intro c d
    have hcar : Carrier z p s k (fun q => c.1 q ∪ d.1 q) := by
      intro t hts
      constructor
      · filter_upwards [(c.2 t hts).1,(d.2 t hts).1] with _ h₁ h₂ using union_subset h₁ h₂
      · filter_upwards [(c.2 t hts).2,(d.2 t hts).2] with _ h₁ h₂
        exact ⟨union_subset h₁.1 h₂.1,h₁.2.union h₂.2⟩
    exact ⟨⟨_,hcar⟩,fun _ hx => Capture.mono hx (Eventually.of_forall fun _ => subset_union_left),
      fun _ hx => Capture.mono hx (Eventually.of_forall fun _ => subset_union_right)⟩
  have hcov : {w : T × X | w.1 ∈ s ∧ w.2 ∈ k w.1} ⊆ ⋃ c : I, U c := by
    rintro ⟨t,x⟩ ⟨hts,hx⟩
    obtain ⟨c,hc',hc''⟩ := exists_carrier hs (ht t hts x hx) ((hk t hts).2.2 x hx)
    exact mem_iUnion.mpr ⟨⟨c,hc'⟩,hc''⟩
  obtain ⟨c,hc⟩ := hc.elim_directed_cover U ho hcov hd
  exact ⟨c.1,c.2,fun t hts x hx => @hc (t,x) ⟨hts,hx⟩⟩

/-- Persistence of compact isolated clusters for small changes in parameter. -/
theorem extend (hs : IsCompact s)
    (hk : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, Cluster (fun v => z (p,v)) k u)
    (ht : ∀ t ∈ s, ∀ x ∈ k t, Tight z (p,t) x) :
    ∃ c, (∀ t, c (p,t) = k t) ∧ ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t), Cluster z c q := by
  classical
  obtain ⟨d,hd,hcap⟩ := carrier_all hs (fun t hts => (hk t hts).self_of_nhds) ht
  refine ⟨fun q => if q.1 = p then k q.2 else d q, fun _ => ite_eq_left rfl, ?_⟩
  intro t hts
  obtain ⟨hk',hp'⟩ := hd t hts
  have he : ∀ᶠ u in 𝓝 t, d (p,u) = k u := by
    have hs' : ∀ᶠ u in 𝓝 t, ∀ x ∈ k u, x ∈ z (p,u) → x ∈ d (p,u) := by
      refine (hk t hts).self_of_nhds.2.1.eventually_forall fun x hx => ?_
      have hlift : ContinuousAt (fun v : T × X => ((p,v.1),v.2)) (t,x) :=
        (continuousAt_const.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
      exact hlift.eventually (hcap t hts x hx)
    filter_upwards [hk',hs',hk t hts] with u h₁ h₂ h₃
    exact h₁.antisymm fun x hx => h₂ x hx (h₃.1 hx)
  have he' : d =ᶠ[𝓝 (p,t)] fun q => if q.1 = p then k q.2 else d q := by
    filter_upwards [continuousAt_snd.eventually he]
    rintro ⟨v,u⟩ hu
    by_cases hv : v = p
    · subst v; exact hu.trans (ite_eq_left rfl).symm
    · exact (ite_eq_right hv).symm
  have hc : ∀ᶠ q in 𝓝 (p,t), ∀ x ∈ d q, Capture z d q x :=
    hp'.self_of_nhds.2.eventually_forall fun x hx =>
      eventually_eventually_nhds.mpr (hcap t hts x (hk'.self_of_nhds hx))
  filter_upwards [he'.eventuallyEq_nhds,hp',hc]
  exact fun _ he h h' => Cluster.congr ⟨h.1,h.2,h'⟩ he
end Yamabe.Degree.Tube

/-!
## Local parameter-compactness for equations with left parametrices
-/

namespace Yamabe.Degree.Tube

variable {P X Y : Type*} [TopologicalSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p : P} {x : X} {f : P → X → Y}

/-- Writing every solution as a graph evaluated at some compact-moving parameter
gives local compactness. -/
theorem tight_graph
    (hf : SmoothFamilyNear f p x)
    {a : X → X} {g : P × X → X}
    (ha : ContinuousAt a x) (ha0 : a x = 0) (haK : ∃ K, IsCompact K ∧ a ⁻¹' K ∈ 𝓝 x)
    (hg : ∀ᶠ w in 𝓝 (p,(0 : X)), ContinuousAt g w)
    (hg0 : g (p,0) = x)
    (he : ∀ᶠ w in 𝓝 (p,x), f w.1 w.2 = 0 → g (w.1,a w.2) = w.2) :
    Tight (fun q => {y | f q y = 0}) p x := by
  intro s hs
  have ht : Tendsto (fun w => (w.1, g w)) (𝓝 (p,(0:X))) (𝓝 (p,x)) := by
    rw [← hg0]
    exact continuousAt_fst.prodMk_nhds hg.self_of_nhds
  have hgood : ∀ᶠ w in 𝓝 (p,(0:X)), ContinuousAt g w ∧ g w ∈ s ∧ SmoothFamilyAt f w.1 (g w) :=
    hg.and ((ht.eventually (continuousAt_snd.eventually hs)).and (ht.eventually hf))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨K,hK,hax⟩ := haK
  obtain ⟨W,hW,hc,hWV⟩ := exists_mem_nhds_isClosed_subset hV
  let R (q : P) := (fun z => g (q,z)) '' (K ∩ W)
  have hin (q : P) (hq : q ∈ U) (z) (hz : z ∈ K ∩ W) :
      ContinuousAt g (q,z) ∧ g (q,z) ∈ s ∧ SmoothFamilyAt f q (g (q,z)) :=
    hUV (show (q,z) ∈ U ×ˢ V from ⟨hq,hWV hz.2⟩)
  refine ⟨fun q => R q ∩ {y | f q y = 0}, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨z,hz,rfl⟩, _⟩
    exact (hin p (mem_of_mem_nhds hU) z hz).2.1
  · have haW : a ⁻¹' W ∈ 𝓝 x := ha.preimage_mem_nhds (by rw [ha0]; exact hW)
    filter_upwards [he,continuousAt_snd.eventually (inter_mem hax haW)] with w hw haw
    intro he
    exact ⟨⟨_,haw,hw he⟩,he⟩
  · filter_upwards [hU] with q hq
    have huc : UpperCompact R q :=
      (UpperCompact.const _ (hK.inter_right hc)).image fun z hz => (hin q hq z hz).1
    refine ⟨inter_subset_right, huc.inter ?_⟩
    rintro _ ⟨z,hz,rfl⟩ hn
    exact (hin q hq z hz).2.2.2.1.eventually_ne hn

/-- If an equation admits a left parametrix at the center, it has the local compactness
property needed for the tube lemma. Indeed, with parametrix c and compact remainder L, at a
solution y of f(q,·) we have (cf - L) y = - L y. The LHS is locally invertible, and the RHS
lies in a compact set. Here we center the linear term at x. -/
theorem tight_equation [CompleteSpace X]
    (hf : SmoothFamilyNear f p x) (hfx : f p x = 0)
    (c : Y →L[ℝ] X)
    (hc : IsCompactOperator ((c.comp (fderiv ℝ (f p) x) - .id ℝ X : X →L[ℝ] X) : X → X)) :
    Tight (fun q => {y | f q y = 0}) p x := by
  let L : X →L[ℝ] X := c.comp (fderiv ℝ (f p) x) - .id ℝ X
  let a (y : X) := - L (y-x)
  let F (w : P × X) := c (f w.1 w.2) + a w.2
  let D (w : P × X) := c.comp (fderiv ℝ (f w.1) w.2) + -L
  have ha : Continuous a :=
    (L.continuous.comp (continuous_id.sub continuous_const)).neg
  have hj : ∀ᶠ w in 𝓝 (p,x), ContinuousAt F w ∧
      HasFDerivAt (fun y => F (w.1,y)) (D w) w.2 := by
    filter_upwards [hf] with w hw
    have ha' : HasFDerivAt a (-L) w.2 := by
      exact (L.hasFDerivAt.comp w.2 ((hasFDerivAt_id w.2).sub_const x)).neg
    exact ⟨(c.continuous.continuousAt.comp hw.2.1).add (ha.comp continuous_snd).continuousAt,
      (c.hasFDerivAt.comp w.2 hw.differentiableAt.hasFDerivAt).add ha'⟩
  have hD : ContinuousAt D (p,x) :=
    (continuousAt_const.clm_comp hf.point.2.2).add continuousAt_const
  have hi : (D (p,x)).IsInvertible := by
    rw [show D (p,x) = .id ℝ X by dsimp [D,L]; abel]
    exact ⟨.refl ℝ X,rfl⟩
  have hz : F (p,x) = 0 := by simp [F,hfx,a]
  obtain ⟨g,hg0,hg,hg',_⟩ := Yamabe.Manifolds.Implicit.inverse_cont hj hD hi
  rw [hz] at hg0 hg
  apply tight_graph hf (a := a) ha.continuousAt (by simp [a]) _ hg hg0
  · filter_upwards [hg'] with w hw hf0
    simpa [F,hf0] using hw
  · obtain ⟨K,hK,hLK⟩ := hc.neg
    have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
      rw [← sub_self x]; exact continuousAt_id.sub continuousAt_const
    exact ⟨K,hK,ht hLK⟩

end Yamabe.Degree.Tube

/-!
## Applying the tube lemma in the gauge quotient

We find tight neighborhoods upstairs via slice and parametrix, transfer to the quotient,
apply the abstract tube lemma, then transfer back to isolated solution sets upstairs.
-/

namespace Yamabe.Degree

open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

namespace Tube

variable {p : P} {f : P → X → Y}

def zeroQ (a : AffineAction G X) (f : X → Y) : Set a.OrbitSpace :=
  a.orbitProjection '' {x | f x = 0}

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
theorem at_zeroQ {f : X → Y} (he : Equivariant a b f)
    {x : X} (h : a.orbitProjection x ∈ zeroQ a f) : f x = 0 := by
  obtain ⟨y,hy,hxy⟩ := h
  obtain ⟨g,rfl⟩ := a.q_eq_q.mp hxy
  rw [he g y, show f y = 0 from hy, map_zero]

theorem tight_zeroQ {x : X}
    (ha : a.Regular)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (hf : SmoothFamilyNear f p x)
    (hfx : f p x = 0) (hfree : a.Free x)
    (hg : (linearization a (f p) x).IsFredholm) :
    Tight (fun q => zeroQ a (f q)) p (a.orbitProjection x) := by
  obtain ⟨B,⟨sl⟩⟩ := ha.has_slice hfree
  let F (q : P) (y : X) := (f q y, B (y-x))
  have hF : SmoothFamilyNear F p x :=
    hf.prodMk (.const_param p (Eventually.of_forall fun _ =>
      (B.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt))
  have hD : HasFDerivAt (F p) ((linearization a (f p) x).augment B) x :=
    hf.point.differentiableAt.hasFDerivAt.prodMk
      (B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have hfr : (fderiv ℝ (F p) x).IsFredholm := by
    rw [hD.fderiv]
    apply hg.augmentation_fredholm
    apply OperatorPair.IsLeftInverse.adm
    intro u
    exact congrArg (fun T : Lie G →L[ℝ] Lie G => T u) sl.left
  obtain ⟨c,_,hc⟩ := hfr.compact_parametrix
  have ht := tight_equation hF (by simp [F,hfx]) c hc

  intro s hs
  obtain ⟨k,hk,hcap,hu⟩ := ht _ (a.continuous_q.continuousAt.preimage_mem_nhds hs)
  refine ⟨fun q => a.orbitProjection '' k q, image_subset_iff.mpr hk, ?_, ?_⟩
  · have hm : Tendsto (fun w : P × X => (w.1,sl.proj w.2)) (𝓝 (p,x)) (𝓝 (p,x)) :=
      continuousAt_fst.prodMk_nhds (sl.tendsto_proj.comp continuousAt_snd)
    have hb : ∀ᶠ w in 𝓝 (p,x),
        a.orbitProjection w.2 ∈ zeroQ a (f w.1) → a.orbitProjection w.2 ∈ a.orbitProjection '' k w.1 := by
      filter_upwards [hm.eventually hcap, continuousAt_fst.eventually he,
        continuousAt_snd.eventually (sl.isOpen.mem_nhds sl.mem)] with w hw hew hu'
      intro hz
      have hq : a.orbitProjection (sl.proj w.2) = a.orbitProjection w.2 := a.q_act ..
      have hz' := at_zeroQ hew (x := sl.proj w.2) (by rw [hq]; exact hz)
      exact ⟨_,hw (show F w.1 (sl.proj w.2) = 0 from Prod.ext hz' (sl.aligned hu')),hq⟩
    filter_upwards [eventually_rep (a := a)
      (r := fun q y => a.orbitProjection y ∈ zeroQ a (f q) → a.orbitProjection y ∈ a.orbitProjection '' k q) hb]
    rintro ⟨q,y⟩ ⟨y',hy,h⟩
    rwa [← show a.orbitProjection y' = y from hy]
  · filter_upwards [hu] with q hq
    refine ⟨?_, hq.2.image (fun _ _ => (a.continuous_q.comp continuous_snd).continuousAt)⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y, congrArg Prod.fst (show F q y = 0 from hq.1 hy), rfl⟩

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
theorem clusterQ {k : P → Set X} (h : IsolatedFamilyAt a f k p)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q)) :
    Cluster (fun q => zeroQ a (f q)) (fun q => a.orbitProjection '' k q) p := by
  refine ⟨image_mono (fun _ hx => h.zero _ hx), h.upper, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  filter_upwards [continuousAt_fst.eventually he, eventually_rep (a := a)
    (r := fun q y => f q y = 0 → y ∈ k q) (h.isol_joint x hx)]
  rintro _ he' ⟨y,hy,h⟩ hz
  exact ⟨y,h (at_zeroQ he' (hy ▸ hz)),hy⟩

omit [LieGroup G] [CompleteSpace X] in
theorem upperQ {k : P → Set X} {c : P → Set a.OrbitSpace}
    (hc : UpperCompact c p)
    (hk : ∀ᶠ q in 𝓝 p, k q = a.orbitProjection ⁻¹' c q) :
    UpperCompact (fun q => a.orbitProjection '' k q) p := by
  apply hc.congr
  filter_upwards [hk] with q hq
  rw [hq, image_preimage_eq _ a.surjective_q]

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
theorem isolatedOrbits {k : P → Set X} {c : P → Set a.OrbitSpace}
    (he : Equivariant a b (f p))
    (hc : Cluster (fun q => zeroQ a (f q)) c p)
    (hk : ∀ᶠ q in 𝓝 p, k q = a.orbitProjection ⁻¹' c q)
    (hf : ∀ x ∈ k p, a.Free x) :
    IsolatedFamilyAt a f k p := by
  have hu := upperQ hc.2.1 hk
  have hp := hk.self_of_nhds
  have hi : ∀ x ∈ k p, ∀ᶠ w in 𝓝 (p,x), f w.1 w.2 = 0 → w.2 ∈ k w.1 := by
    rw [hp]
    intro x hx
    have hm : ContinuousAt (fun w : P × X => (w.1,a.orbitProjection w.2)) (p,x) :=
      continuousAt_fst.prodMk_nhds (a.continuous_q.comp continuous_snd).continuousAt
    filter_upwards [continuousAt_fst.eventually hk, hm.eventually (hc.2.2 (a.orbitProjection x) hx)]
      with w hw hw' hz
    rw [hw]
    exact hw' ⟨_,hz,rfl⟩
  refine ⟨⟨?_, ?_, hf, hu.1, ?_⟩, hi, hu⟩
  · rw [hp]
    intro g x hx
    rw [mem_preimage, a.q_act]
    exact hx
  · rw [hp]
    exact fun _ hx => at_zeroQ he (hc.1 hx)
  · intro x hx
    exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually (hi x hx)

theorem isolatedFamily_prod [T2Space T]
    {f : P × T → X → Y} {p : P} {s : Set T}
    {k : T → Set X}
    (hs : IsCompact s)
    (ha : ∀ _t ∈ s, a.Regular)
    (h : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, IsolatedFamilyAt a (fun v => f (p,v)) k u)
    (hg : ∀ t ∈ s, ∀ x ∈ k t, (linearization a (f (p,t)) x).IsFredholm)
    (he : ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t), Equivariant a b (f q))
    (hc : ∀ t ∈ s, ∀ x ∈ k t, SmoothFamilyNear f (p,t) x) :
    ∃ K : P × T → Set X, (∀ t, K (p,t) = k t) ∧ ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t),
      IsolatedFamilyAt a f K q := by
  classical
  let z (q) := zeroQ a (f q)
  let kQ (t) := a.orbitProjection '' k t
  have hk : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, Cluster (fun v => z (p,v)) kQ u := by
    intro t ht
    have he' : ∀ᶠ u in 𝓝 t, Equivariant a b (f (p,u)) :=
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually (he t ht)
    filter_upwards [h t ht, he'.eventually_nhds] with u hu hu'
    exact clusterQ hu hu'
  have ht : ∀ t ∈ s, ∀ x ∈ kQ t, Tight z (p,t) x := by
    rintro t hts _ ⟨x,hx,rfl⟩
    have h₀ := (h t hts).self_of_nhds
    exact tight_zeroQ (ha t hts) (he t hts) (hc t hts x hx) (h₀.zero x hx)
      (h₀.free x hx) (hg t hts x hx)
  obtain ⟨c,hc0,hc'⟩ := extend hs hk ht

  let K (q : P × T) := if q.1 = p then k q.2 else a.orbitProjection ⁻¹' c q
  have hK0 (t) : K (p,t) = k t := ite_eq_left rfl
  refine ⟨K,hK0,?_⟩
  intro t hts
  have hKe : ∀ᶠ q in 𝓝 (p,t), K q = a.orbitProjection ⁻¹' c q := by
    filter_upwards [continuousAt_snd.eventually (h t hts)]
    rintro ⟨r,u⟩ hu
    by_cases hr : r = p
    · subst r
      rw [hK0,hc0]
      refine (subset_preimage_image _ _).antisymm ?_
      rintro x ⟨y,hy,hxy⟩
      obtain ⟨g,rfl⟩ := a.q_eq_q.mp hxy
      exact hu.stable g hy
    · exact ite_eq_right hr
  have hfree : ∀ᶠ q in 𝓝 (p,t), ∀ x ∈ K q, a.Free x := by
    refine (upperQ (hc' t hts).self_of_nhds.2.1 hKe).eventually_invariant ?_
      (Eventually.of_forall fun _ _ hx g => hx.act g)
    rw [hK0]
    exact fun x hx => continuousAt_snd.eventually ((ha t hts).isOpen_free.mem_nhds
      ((h t hts).self_of_nhds.free x hx))
  filter_upwards [he t hts,hc' t hts,hKe.eventually_nhds,hfree] with q heq hcq hKq hfq
  exact isolatedOrbits heq hcq hKq hfq

end Tube

public theorem IsolatedLocus.deform_of_persistence {f : P → X → Y} {p : P} {k : Set X}
    (hk : IsolatedLocus a (f p) k) (ha : a.Regular)
    (hg : ∀ x ∈ k, (linearization a (f p) x).IsFredholm)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (hc : ∀ x ∈ k, ∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt f w.1 w.2) :
    ∃ K : P → Set X, K p = k ∧ ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f K q := by
  let s : Set Unit := {()}
  let f' (z : P × Unit) := f z.1
  have he' : ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t), Equivariant a b (f' q) :=
    fun t _ => by
      have := (show ContinuousAt Prod.fst (p,t) from continuousAt_fst).eventually he
      exact this
  have hc' : ∀ t ∈ s, ∀ x ∈ k, SmoothFamilyNear f' (p,t) x :=
    fun _ _ x hx => SmoothFamilyNear.comp_param (g := Prod.fst) (hc x hx)
      (Eventually.of_forall fun _ => continuousAt_fst)
  obtain ⟨K,hK0,hK⟩ := Tube.isolatedFamily_prod (f := f') (k := fun _ => k)
    isCompact_singleton (fun _ _ => ha)
    (fun _ _ => Eventually.of_forall (fun t => hk.const t))
    (fun _ _ => hg) he' hc'
  have hi (r : P) : ContinuousAt (fun q => (q,())) r :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨fun q => K (q,()),hK0 (),?_⟩
  filter_upwards [(hi p).eventually (hK () rfl)] with q hq
  exact IsolatedFamilyAt.comp (r := fun q => (q,())) hq (hi q)

end Yamabe.Degree

/-!
## Orientations of persistent clusters

Off-solution orientation data, as a germ, behaves equivariantly over the
free quotient. Reorient by straight-segment transport (segments are good
near base solutions). This local data suffices: nearby, thanks to compactness
and equivariance, one has germs everywhere along the perturbed cluster.
-/

namespace Yamabe.Degree

open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

/-! First uniqueness, simpler. -/

omit [CompleteSpace Y] [CompleteSpace X] in
public theorem OrientedFamilyAt.eventually_orient_eq_of_persistence
    {f : P → X → Y} {p : P}
    {k l : P → Set X} {o o' : ∀ q, OrientationField a (f q)}
    (hk : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f k o q)
    (hl : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f l o' q)
    (he : k p = l p)
    (ho : ∀ x ∈ k p, o p x = o' p x) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ k q, ∀ᶠ y in 𝓝 x, o q y = o' q y := by
  have he' : k =ᶠ[𝓝 p] l := IsolatedFamilyAt.eventually_eq
    (hk.mono fun _ h => h.toIsolatedFamilyAt) (hl.mono fun _ h => h.toIsolatedFamilyAt) he
  have hbase : ∀ x ∈ k p, ∀ᶠ w in 𝓝 (p,x), o w.1 w.2 = o' w.1 w.2 := by
    intro x hx
    have hx' : x ∈ l p := he ▸ hx
    have h := (hk.self_of_nhds.soundAt hx).plim.eventually_eq_iff
      (hl.self_of_nhds.soundAt hx').plim
    exact h.mono fun _ hh => hh.mpr (ho x hx)
  have hr := hk.self_of_nhds.upper.eventually_exists_rep (r := fun q x => o q x = o' q x) hbase
  filter_upwards [hr,hk,hl,he'] with q hrq hkq hlq heq x hx
  obtain ⟨g,hg⟩ := hrq x hx
  have hx' : x ∈ l q := heq ▸ hx
  have h1 := hkq.soundAt hx
  have h2 := hlq.soundAt hx'
  have eq : o q x = o' q x :=
    (OperatorPair.isoTransport _ _ _ _ _).injective ((h1.respects g).trans (hg.trans (h2.respects g).symm))
  exact (h1.soundAt.plim.eventually_eq_iff h2.soundAt.plim).mono fun _ hh => hh.mpr eq

/-! Gauge invariance of orientation data as a germ. -/

namespace Tube

variable {f : P → X → Y} {o : ∀ q, OrientationField a (f q)}
  {p : P} {x : X}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem tendsto_linearization (a : AffineAction G X) (hc : SmoothFamilyAt f p x) :
    Tendsto (fun w : P × X => linearization a (f w.1) w.2) (𝓝 (p,x)) (𝓝 (linearization a (f p) x)) := by
  rw [OperatorPair.tendsto_iff]
  exact ⟨(a.continuous_velocity.comp continuous_snd).continuousAt, hc.2.2⟩

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
theorem family_act
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (h : SmoothFamilyNear f p x) (g : G) :
    SmoothFamilyNear f p (a.act g x) := by
  have hi : SmoothFamilyNear (fun _ => a.act g⁻¹) p (a.act g x) :=
    SmoothFamilyNear.const_param _ (Eventually.of_forall fun _ =>
      ((a.lin g⁻¹).contDiff.add contDiff_const).contDiffAt)
  have h' : SmoothFamilyNear f p (a.act g⁻¹ (a.act g x)) := by rwa [a.inv_act_act]
  apply ((h'.comp hi).post (b.lin g).contDiff).congr
  filter_upwards [continuousAt_fst.eventually he] with w hw
  change b.lin g (f w.1 (a.act g⁻¹ w.2)) = _
  rw [← hw, a.act_inv_act]
  rfl

def SoundGerm (a : AffineAction G X) (b : SmoothRepresentation G Y)
    (f : P → X → Y) (o : ∀ q, OrientationField a (f q)) (p : P) (x : X) : Prop :=
  ∀ᶠ w in 𝓝 (p,x), FamilyDataAt a b f o 0 w.1 w.2

omit [LieGroup G] [CompleteSpace X] in
theorem inv_shift (a : AffineAction G X) (p : P) (x : X) (g : G) :
    Tendsto (fun w => (w.1, a.act g⁻¹ w.2)) (𝓝 (p,a.act g x)) (𝓝 (p,x)) := by
  have : Continuous (fun w : P × X => (w.1,a.act g⁻¹ w.2)) :=
    continuous_fst.prodMk ((a.continuous_act_const _).comp continuous_snd)
  simpa only [a.inv_act_act] using this.tendsto (p,a.act g x)

theorem SoundGerm.sound_act (h : SoundGerm a b f o p x)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q)) (g : G) :
    FamilyDataAt a b f o 0 p (a.act g x) := by
  unfold SoundGerm at h
  have s := h.self_of_nhds
  have e := he.self_of_nhds
  have i := e.iso g x
  have hc := (family_act he (h.mono fun _ h => h.familyC) g).point
  refine ⟨hc, i.fredholm s.fredholm, (i.index_eq s.fredholm).symm.trans s.index, ?_, ?_⟩
  · exact fun r => ((e.invariantOrientation_mul s.fredholm (o p) r g).mp (s.respects _)).mp (s.respects g)
  · have hm := inv_shift a p x g
    have hi : ∀ᶠ w in 𝓝 (p,a.act g x),
        (linearization a (f w.1) (a.act g⁻¹ w.2)).Iso (linearization a (f w.1) w.2)
          (a.lin g) (b.lin g) (Lie.Ad G g) := by
      filter_upwards [continuousAt_fst.eventually he] with w hw
      simpa only [a.act_inv_act] using hw.iso g (a.act g⁻¹ w.2)
    rw [← s.respects g]
    refine (PairOrientationLimit.imap (s.plim.comp hm) i hi
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds).congr ?_
    filter_upwards [hm.eventually h] with w hw
    have hw' : InvariantOrientation a b (f w.1) (o w.1) (a.act g⁻¹ w.2) g := hw.respects g
    rw [InvariantOrientation, a.act_inv_act] at hw'
    exact hw'

theorem SoundGerm.act (h : SoundGerm a b f o p x)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q)) (g : G) :
    SoundGerm a b f o p (a.act g x) := by
  have hm := inv_shift a p x g
  filter_upwards [hm.eventually (eventually_eventually_nhds.mpr h),
    continuousAt_fst.eventually he.eventually_nhds] with w hw hw'
  simpa only [a.act_inv_act] using SoundGerm.sound_act hw hw' g

end Tube

open Tube

public theorem OrientedFamilyAt.eventually_of_persistence
    {f : P → X → Y} {p : P} {k : P → Set X} {o : ∀ q, OrientationField a (f q)}
    (h : OrientedFamilyAt a b f k o p)
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f k q)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q)) :
    ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f k o q := by
  have hs : ∀ᶠ q in 𝓝 p, ∀ x ∈ k q, SoundGerm a b f o q x :=
    h.upper.eventually_invariant (fun x hx => (h.sound x hx).eventually_nhds)
      (he.eventually_nhds.mono fun _ he _ h => h.act he)
  filter_upwards [hs,hk,he] with q hs hk he
  exact ⟨hk,h.aGood,h.bGood,he,hs⟩

/-! Straight-line reorientation -/

open unitInterval

omit [CompleteSpace X] [CompleteSpace Y] in
public theorem reorient_self_of_persistence {f : X → Y} (o : OrientationField a f) :
    reorient o f = o := by
  funext x
  exact OperatorPair.segmentTransport_self (linearization a f x) (o x)

public theorem OrientedFamilyAt.reorientAt_of_persistence
    {f g : P → X → Y} {p : P} {k l : P → Set X} {o : ∀ q, OrientationField a (f q)}
    (h : OrientedFamilyAt a b f k o p)
    (hl : IsolatedFamilyAt a g l p)
    (hp : f p = g p) (hs : l p ⊆ k p)
    (hf : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (hg : ∀ᶠ q in 𝓝 p, Equivariant a b (g q))
    (hc : ∀ x ∈ l p, ∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt g w.1 w.2) :
    OrientedFamilyAt a b g l (fun r => reorient (o r) (g r)) p := by
  refine ⟨hl,h.aGood,h.bGood,hg.self_of_nhds,?_⟩
  intro x hx
  have hu := h.sound x (hs hx)
  have s := hu.self_of_nhds
  have tv := tendsto_linearization a (hc x hx).self_of_nhds
  rw [← hp] at tv
  have tseG : Tendsto
      (fun w => (linearization a (f w.1) w.2, linearization a (g w.1) w.2))
      (𝓝 (p,x)) (𝓝 (linearization a (f p) x, linearization a (f p) x)) :=
    s.plim.tends.prodMk_nhds tv
  have hv : ∀ᶠ w in 𝓝 (p,x),
      (linearization a (g w.1) w.2).IsFredholm ∧ (linearization a (g w.1) w.2).index = 0 := by
    filter_upwards [tv.eventually s.fredholm.eventually, continuousAt_fst.eventually hg]
      with w hw he
    obtain ⟨hgood,hidx⟩ := hw (he.compact h.bGood _)
    exact ⟨hgood,hidx.trans s.index⟩
  have hseg : ∀ᶠ w in 𝓝 (p,x),
      ∀ t : I, ((linearization a (f w.1) w.2).segment (linearization a (g w.1) w.2) t).IsFredholm := by
    filter_upwards [tseG.eventually s.fredholm.eventually_isFredholm_segment, hu, hv] with w hw hu hv
    exact hw hu.fredholm hv.1 rfl
  filter_upwards [hu,hv,hc x hx,hseg.eventually_nhds,
      continuousAt_fst.eventually hf, continuousAt_fst.eventually hg]
    with w hu hv hc hseg hef heg
  refine ⟨hc,hv.1,hv.2,fun r => ?_,?_⟩
  · unfold InvariantOrientation reorient
    rw [(hef.iso r _).isoTransport_segmentTransport (heg.iso r _) hseg.self_of_nhds, hu.respects r]
  · exact PairOrientationLimit.segmentTransport hu.plim (tendsto_linearization a hc) hseg.self_of_nhds hseg

/-! The deformation theorem -/

public theorem OrientedEquation.deform_of_persistence {f : P → X → Y} {p : P} {k : Set X}
    {o : OrientationField a (f p)}
    (h : OrientedEquation a b (f p) k o)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (hc : ∀ x ∈ k, ∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt f w.1 w.2) :
    ∃ K : P → Set X, K p = k ∧ ∀ᶠ q in 𝓝 p,
      OrientedFamilyAt a b f K (fun r => reorient o (f r)) q := by
  obtain ⟨K,hK,hK'⟩ := h.toIsolatedLocus.deform_of_persistence h.aGood
    (fun _ hx => (h.soundAt hx).fredholm) he hc
  refine ⟨K,hK,OrientedFamilyAt.eventually_of_persistence ?_ hK' he⟩
  exact (h.const p).reorientAt_of_persistence hK'.self_of_nhds rfl hK.subset
    (Eventually.of_forall fun _ => h.equiv) he (fun x hx => hc x (hK ▸ hx))

public theorem exists_deform_prod_of_persistence [T2Space T]
    {f : P × T → X → Y} {p : P} {s : Set T}
    {k : T → Set X} {o : ∀ t, OrientationField a (f (p,t))}
    (hs : IsCompact s)
    (h : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, OrientedFamilyAt a b (fun v => f (p,v)) k o u)
    (he : ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t), Equivariant a b (f q))
    (hc : ∀ t ∈ s, ∀ x ∈ k t, ∀ᶠ w in 𝓝 ((p,t),x), SmoothFamilyAt f w.1 w.2) :
    ∃ K : P × T → Set X, (∀ t, K (p,t) = k t) ∧ ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t),
      OrientedFamilyAt a b f K (fun r => reorient (o r.2) (f r)) q := by
  obtain ⟨K,hK,hK'⟩ := isolatedFamily_prod hs
    (fun t ht => (h t ht).self_of_nhds.aGood)
    (fun t ht => (h t ht).mono fun _ h => h.toIsolatedFamilyAt)
    (fun t ht _ hx => ((h t ht).self_of_nhds.soundAt hx).fredholm) he hc
  refine ⟨K,hK,fun t ht => OrientedFamilyAt.eventually_of_persistence ?_ (hK' t ht) (he t ht)⟩
  have hb : OrientedFamilyAt a b (fun q : P × T => f (p,q.2)) (fun q => k q.2)
      (fun q => o q.2) (p,t) :=
    OrientedFamilyAt.comp (q := (p,t)) (r := Prod.snd) (h t ht).self_of_nhds continuous_snd
  refine hb.reorientAt_of_persistence (hK' t ht).self_of_nhds rfl (hK t).subset ?_
    (he t ht) (fun x hx => hc t ht x ((hK t).subset hx))
  filter_upwards [continuousAt_snd.eventually (h t ht)] with q hq
  exact hq.equiv

end Yamabe.Degree

end OAI
