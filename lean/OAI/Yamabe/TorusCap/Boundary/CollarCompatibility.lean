module
public import OAI.Yamabe.Monopole.ConfigurationPullback
public import OAI.Yamabe.Monopole.EquationPullback
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Manifolds.Tube.Differential
public import OAI.Yamabe.Manifolds.MeasuredManifold

namespace OAI

/-!
# Composition helpers for pull-and-gauge operations

For example, a collar restriction followed by a global pullback in fact
transports along the composite base map and composite change-of-frame.
If those composite maps are *known on the collar*, we can compute the
result there. We need this to identify the left/right restrictions after
cutting as simply the cut fields restricted to a half tube.
-/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus
open Manifolds Monopole Set Filter Topology

variable {X EX : Type} [TopologicalSpace X] [Space X] [Model X EX]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [RegularModel X ⊤]
variable {Y EY : Type} [TopologicalSpace Y] [Space Y] [Model Y EY]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [RegularModel Y ⊤]
variable {Z EZ : Type} [TopologicalSpace Z] [Space Z] [Model Z EZ]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [RegularModel Z ⊤]

section General

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- A smooth base map with smooth gauge for transport from Q to P. -/
structure DomainMap (P : Bundle X G) (Q : Bundle Y G) (f : X → Y) (a : X → G)
    (s : Set X) (t : Set Y) : Prop where
  uds : UniqueDiffOnLeaves s
  udt : UniqueDiffOnLeaves t
  dst : P.RegularOn ⊤ s
  source : Q.RegularOn ⊤ t
  so : SmoothOn ⊤ f s
  maps : MapsTo f s t
  hom : (Q.pull f).SmoothBundleMapOn P ⊤ a s

variable {P : Bundle X G} {Q : Bundle Y G} {R : Bundle Z G}
  {s : Set X} {t : Set Y} {u : Set Z}
  {f f' : X → Y} {g : Y → Z} {a a' : X → G} {b : Y → G}

omit [RegularModel X ⊤] [RegularModel Y ⊤] [LieGroup G] in
lemma DomainMap.source_pull (h : DomainMap P Q f a s t) : (Q.pull f).RegularOn ⊤ s :=
  h.source.pull h.so h.maps

omit [RegularModel X ⊤] [RegularModel Y ⊤] [RegularModel Z ⊤] [LieGroup G] in
lemma DomainMap.hom_pull (h : DomainMap P Q f a s t) (k : DomainMap Q R g b t u) :
    (R.pull (g ∘ f)).SmoothBundleMapOn (Q.pull f) ⊤ (b ∘ f) s :=
  k.hom.pull h.so h.maps

omit [RegularModel X ⊤] [RegularModel Y ⊤] [RegularModel Z ⊤] [LieGroup G] in
lemma DomainMap.source2 (h : DomainMap P Q f a s t) (k : DomainMap Q R g b t u) :
    (R.pull (g ∘ f)).RegularOn ⊤ s :=
  k.source_pull.pull h.so h.maps

end General

section Eq

/-- Pull and reframe an equation. -/
@[expose] def passQ (P : Bundle X SO4) (Q : Bundle Y SO4) (f : X → Y) (a : X → SO4)
    (s : Set X) (q : Equation Y) : Equation X :=
  (q.pullW f s).frameW (Q.pull f) P a s

variable {P : Bundle X SO4} {Q : Bundle Y SO4} {R : Bundle Z SO4}
  {s : Set X} {t : Set Y} {u : Set Z}
  {f f' : X → Y} {g : Y → Z} {a a' : X → SO4} {b : Y → SO4}

lemma DomainMap.passQ_comp (h : DomainMap P Q f a s t) (k : DomainMap Q R g b t u) (q : Equation Z) :
    (passQ P Q f a s (passQ Q R g b t q)).AgreesOn
      (passQ P R (g ∘ f) (a * (b ∘ f)) s q) s := by
  have h₁ := Equation.pullW_frameW h.uds h.udt (h.so.of_le le_top) h.maps
    (k.hom.of_le le_top) (q.pullW g t)
  have h₂ := Equation.pullW_comp h.uds h.udt (k.so.of_le le_top) (h.so.of_le le_top) h.maps q
  have h₃ := Equation.frameW_mul h.uds ((h.source2 k).of_le le_top) (h.source_pull.of_le le_top)
    (h.dst.of_le le_top) ((h.hom_pull k).of_le le_top) (h.hom.of_le le_top) (q.pullW (g ∘ f) s)
  exact (h₁.trans h₂.symm.frameW).frameW.trans h₃.symm

lemma DomainMap.passQ_mono (h : DomainMap P Q f a s t) {r : Set X} (hr : UniqueDiffOnLeaves r)
    (hrs : r ⊆ s) (q : Equation Y) :
    (passQ P Q f a r q).AgreesOn (passQ P Q f a s q) r :=
  (Equation.pullW_mono hr h.uds hrs (h.so.of_le le_top) q).frameW.trans
    (Equation.frameW_mono hr h.uds hrs (h.hom.of_le le_top))

omit [RegularModel Y ⊤] in
lemma passQ_congr (hf : EqOn f f' s) (ha : EqOn a a' s) (q : Equation Y) :
    (passQ P Q f a s q).AgreesOn (passQ P Q f' a' s q) s := by
  exact (Equation.pullW_congr hf q).frameW_congr (Q.agreesOn_pull hf) .rfl ha

end Eq

section X

/-- Pull and gauge a configuration. -/
@[expose] def passX (P : Bundle X SpinGaugeGroup) (Q : Bundle Y SpinGaugeGroup) (f : X → Y) (a : X → SpinGaugeGroup)
    (s : Set X) (z : Configuration Y) : Configuration X :=
  (Q.pull f).actWithin P a (Configuration.pullW f z s) s

variable {P : Bundle X SpinGaugeGroup} {Q : Bundle Y SpinGaugeGroup} {R : Bundle Z SpinGaugeGroup}
  {s : Set X} {t : Set Y} {u : Set Z}
  {f f' : X → Y} {g : Y → Z} {a a' : X → SpinGaugeGroup} {b : Y → SpinGaugeGroup}

lemma DomainMap.passX_comp (h : DomainMap P Q f a s t) (k : DomainMap Q R g b t u)
    (z : Configuration Z) :
    EqOn (passX P Q f a s (passX Q R g b t z))
      (passX P R (g ∘ f) (a * (b ∘ f)) s z) s := by
  intro x hx
  have h₁ := Bundle.pullWithin_actWithin hx h.uds h.udt ((h.so x hx).of_le le_top) h.maps
    ((k.hom _ (h.maps hx)).of_le le_top) (Configuration.pullW g z t)
  have h₂ := Configuration.pullW_comp hx h.uds h.udt ((k.so _ (h.maps hx)).of_le le_top)
    ((h.so x hx).of_le le_top) h.maps z
  have h₃ := Bundle.actWithin_mul hx h.uds ((h.source2 k x hx).of_le le_top)
    ((h.source_pull x hx).of_le le_top) ((h.dst x hx).of_le le_top)
    ((h.hom_pull k x hx).of_le le_top) ((h.hom x hx).of_le le_top)
    (Configuration.pullW (g ∘ f) z s)
  refine Eq.trans ?_ h₃.symm
  exact Bundle.actWithin_inj.mpr (h₁.trans (Bundle.actWithin_inj.mpr h₂.symm))

lemma DomainMap.passX_mono (h : DomainMap P Q f a s t) {r : Set X} (hr : UniqueDiffOnLeaves r)
    (hrs : r ⊆ s) (z : Configuration Y) :
    EqOn (passX P Q f a r z) (passX P Q f a s z) r := by
  intro x hx
  have hm : s ∈ 𝓝[r] x := mem_of_superset self_mem_nhdsWithin hrs
  exact (Bundle.actWithin_mono hx hr h.uds hm ((h.hom x (hrs hx)).of_le le_top) _).trans <|
    Bundle.actWithin_inj.mpr (Configuration.pullW_mono hx hr h.uds hm ((h.so x (hrs hx)).of_le le_top) z)

omit [RegularModel Y ⊤] in
lemma passX_congr (hf : EqOn f f' s) (ha : EqOn a a' s) (z : Configuration Y) :
    EqOn (passX P Q f a s z) (passX P Q f' a' s z) s := by
  intro x hx
  exact (Q.agreesOn_pull hf _ hx).actWithin_congr .rfl
    (by rw [insert_eq_of_mem hx]; exact ha.eventuallyEq_nhdsWithin)
    (Configuration.pullW_congr hx hf.eventuallyEq_nhdsWithin rfl)

lemma passX_id (hs : UniqueDiffOnLeaves s) (z : Configuration X) :
    EqOn (passX P P id 1 s z) z s := by
  unfold passX
  rw [Bundle.pull_id, Bundle.actWithin_one]
  exact fun _ hx => Configuration.pullW_id hx hs z

lemma DomainMap.xw (h : DomainMap P Q f a s t) {n : ℕ∞} {x : X} (hx : x ∈ s)
    {z : Configuration Y} (hz : Q.SmoothConfigWithin n z t (f x)) :
    P.SmoothConfigWithin n (passX P Q f a s z) s x :=
  (hz.pullWithin hx h.uds h.udt ((h.so x hx).of_le le_top) h.maps
      ((h.source _ (h.maps hx)).of_le le_top)).actWithin hx h.uds
    ((h.source_pull x hx).of_le le_top) ((h.dst x hx).of_le le_top)
    ((h.hom x hx).of_le le_top)

end X

end Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus

end
end OAI

namespace OAI

/-!
# Compatibility of collar restriction with framed inclusion

A collar restriction has the base map `t.embedding` along with gauge `fr⁻¹`.
A gluing inclusion has its own gauge, and the gluing compatibility
laws say composing first with the collar restriction just gives the
collar map and gauge of the glued manifold, on that half of the tube.
Therefore these compositions induce the same transport of equations
and configurations there.
-/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus
open Manifolds Monopole Set Filter Topology

venues X EX

variable {t : Tube X Tor3}

section Tube

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {P : FramedBundle X Tor3 G}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma passCut (ht : t.Regular) (hP : P.Compatible t) :
    DomainMap 1 P.bundle t.embedding P.frame⁻¹ t.domain univ where
  uds := t.uniqueDiffOnLeaves_domain
  udt := uniqueDiffOnLeaves_univ
  dst := Bundle.regularOn_one
  source := hP.regular_bundle.regularOn
  so := ht.smoothOn
  maps := mapsTo_univ _ _
  hom := hP.smooth_frame.smoothBundleMapOn.inv

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma passCut' (ht : t.Regular) (hP : P.Compatible t) :
    DomainMap 1 P.bundle t.embedding P.frame⁻¹ t.domain t.range where
  uds := t.uniqueDiffOnLeaves_domain
  dst := Bundle.regularOn_one
  udt := uniqueDiffOnLeaves_of_isOpen ht.isOpen
  source := hP.regular_bundle.regularOn
  maps := t.mapsTo
  so := ht.smoothOn
  hom := hP.smooth_frame.smoothBundleMapOn.inv

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [LieGroup G] in
lemma passBack (ht : t.Regular) (hP : P.Compatible t) :
    DomainMap P.bundle 1 t.inv (P.frame ∘ t.inv) t.range t.domain where
  uds := uniqueDiffOnLeaves_of_isOpen ht.isOpen
  udt := t.uniqueDiffOnLeaves_domain
  dst := hP.regular_bundle.regularOn
  source := Bundle.regularOn_one
  so := ht.smoothOn_inv
  maps := t.mapsTo_inv
  hom := by
    have h := hP.smooth_frame.pull ht.smoothOn_inv t.mapsTo_inv
    have e : EqOn (t.embedding ∘ t.inv) id t.range := fun _ hx => t.embedding_inv hx
    exact ((P.bundle.agreesOn_pull e).smoothFrameOn h).smoothBundleMapOn

end Tube

venues Y EY
variable {w : Tube Y Tor3} {f : X → Y}

section Incl

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- A bundle map compatible with the collars. Used for left and right inclusions. -/
structure DegreeComparison (t : Tube X Tor3) (P : FramedBundle X Tor3 G)
    (w : Tube Y Tor3) (Q : FramedBundle Y Tor3 G) (f : X → Y) (a : X → G) : Prop where
  ht : t.Regular
  hP : P.Compatible t
  hw : w.Regular
  hQ : Q.Compatible w
  sm : Smooth ⊤ f
  iso : ∀ x, (diff f x).IsInvertible
  gauge : (Q.bundle.pull f).SmoothBundleMap P.bundle ⊤ a
  sub : t.domain ⊆ w.domain
  base : EqOn (f ∘ t.embedding) w.embedding t.domain
  fr : ∀ p ∈ t.domain, a (t p) * Q.frame p = P.frame p

variable {P : FramedBundle X Tor3 G} {Q : FramedBundle Y Tor3 G} {a : X → G}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ EY]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [LieGroup G] in
lemma DegreeComparison.frame (h : DegreeComparison t P w Q f a) :
    EqOn (P.frame⁻¹ * (a ∘ t.embedding)) Q.frame⁻¹ t.domain := by
  intro p hp
  change (P.frame p)⁻¹ * a (t p) = (Q.frame p)⁻¹
  rw [← h.fr p hp, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [LieGroup G] in
lemma DegreeComparison.pass (h : DegreeComparison t P w Q f a) :
    DomainMap P.bundle Q.bundle f a univ univ :=
  ⟨uniqueDiffOnLeaves_univ, uniqueDiffOnLeaves_univ, h.hP.regular_bundle.regularOn, h.hQ.regular_bundle.regularOn, h.sm.smoothOn, mapsTo_univ _ _, h.gauge.smoothBundleMapOn⟩

venues L EL
venues R ER

variable {g : Glue L R Y Tor3} {s : BundleGluing L R Y Tor3 G}

omit [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [LieGroup G] [FiniteDimensional ℝ EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R]
    [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] in
lemma linkLeft (hg : g.Regular) (hs : s.Compatible g) :
    DegreeComparison g.leftTube s.left g.tube s.whole g.left s.identifyLeft :=
  ⟨hg.regular_leftTube, hs.left, hg.tube, hs.whole, hg.smooth_left, hg.invertible_left, hs.regular_left_map,
    fun _ hp => (g.leftTube_dom.mp hp).1, fun _ hp => g.left_emb hp, hs.left_frame⟩

omit [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [LieGroup G] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L]
    [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R]
    [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] in
lemma linkRight (hg : g.Regular) (hs : s.Compatible g) :
    DegreeComparison g.rightTube s.right g.tube s.whole g.right s.identifyRight :=
  ⟨hg.regular_rightTube, hs.right, hg.tube, hs.whole, hg.smooth_right, hg.invertible_right, hs.regular_right_map,
    fun _ hp => (g.rightTube_dom.mp hp).1, fun _ hp => g.right_emb hp, hs.right_frame⟩

end Incl

section Eq

variable {P : FramedBundle X Tor3 SO4} {Q : FramedBundle Y Tor3 SO4} {a : X → SO4} {q : Equation Y}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ EY] in
lemma DegreeComparison.good (h : DegreeComparison t P w Q f a) (hq : q.RegularBackground Q.bundle) :
    (passQ P.bundle Q.bundle f a univ q).RegularBackground P.bundle :=
  (hq.pull h.sm h.iso h.hQ.regular_bundle).frame (h.hQ.regular_bundle.pull h.sm) h.hP.regular_bundle h.gauge

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma DegreeComparison.standardOnCollar (h : DegreeComparison t P w Q f a)
    (hq : StandardEquation w Q q) :
    StandardEquation t P (passQ P.bundle Q.bundle f a univ q) :=
  ((passCut h.ht h.hP).passQ_comp h.pass q).trans <|
    (passQ_congr h.base h.frame q).trans <|
      ((passCut h.hw h.hQ).passQ_mono t.uniqueDiffOnLeaves_domain h.sub q).trans <|
        Equation.AgreesOn.mono hq h.sub

end Eq

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma DegreeComparison.cut {P : FramedBundle X Tor3 SpinGaugeGroup}
    {Q : FramedBundle Y Tor3 SpinGaugeGroup} {a : X → SpinGaugeGroup}
    (h : DegreeComparison t P w Q f a) (z : Configuration Y) :
    EqOn (passX 1 P.bundle t.embedding P.frame⁻¹ t.domain (passX P.bundle Q.bundle f a univ z))
      (passX 1 Q.bundle w.embedding Q.frame⁻¹ w.domain z) t.domain :=
  ((passCut h.ht h.hP).passX_comp h.pass z).trans <|
    (passX_congr h.base h.frame z).trans <|
      (passCut h.hw h.hQ).passX_mono t.uniqueDiffOnLeaves_domain h.sub z

end Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus

end

end OAI
