module
public import OAI.Yamabe.Manifolds.FramedBundle.Restriction
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity

namespace OAI

noncomputable section
public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.PotentialRestriction

open Set Filter Topology Bundle Connection

venues X EX
venues Y EY
include EX EY

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

section Extension

variable {P : FramedBundle X Y G} {t : Tube X Y}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Instead of gauging in tube coordinates, gauge in a frame on X
whose pullback agrees with the tube frame. -/
private lemma as_pull (ht : t.Regular) (A : Connection X G) {z} (hz : z ∈ t.domain)
    {F : X → G} (he : EqOn P.frame (F ∘ t.embedding) t.domain)
    (hF : P.bundle.SmoothFrameWithin 1 F univ (t z)) :
    P.potential t A z = pullWithin t.embedding t.domain (P.bundle.potential F A) z := by
  have hp := potentialWithin_pullWithin hz t.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ ((ht.smoothOn _ hz).of_le le_top)
    (fun _ _ => trivial) hF A
  exact (potentialWithin_congr hz
    (by filter_upwards [self_mem_nhdsWithin] with w hw; exact he hw)
    rfl).trans hp

private abbrev tubeFrame (P : FramedBundle X Y G) (t : Tube X Y) := P.frame ∘ t.inv

omit EX [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace X]
    [Space X] [Model X EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] EY [NormedAddCommGroup EY]
    [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace Y] [Space Y] [Model Y EY]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [Group G] [TopologicalSpace G] [Space G] [LieGroup G] in
private lemma tubeFrame_agrees : EqOn P.frame (tubeFrame P t ∘ t.embedding) t.domain :=
  fun _ hz => congrArg P.frame (t.inv_embedding hz).symm

omit EX [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [Model X EX]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] EY [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [Model Y EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology
    Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [LieGroup G] in
private lemma tubeFrame_smooth (h : P.Compatible t) (ht : t.Regular)
    {x} (hx : x ∈ t.range) :
    P.bundle.SmoothFrameWithin ⊤ (tubeFrame P t) univ x :=
  (h.frame_range ht).smoothFrameAt (ht.mem_nhds hx)

/-- Inverse construction locally: pull prescribed potential into X,
then gauge the trivial bundle into P using the tube frame. -/
private abbrev extendPotential (P : FramedBundle X Y G) (t : Tube X Y)
    (a : Connection (ℝ × Y) G) : Connection X G :=
  (1 : Bundle X G).gauge P.bundle (tubeFrame P t) (Connection.pull t.inv a)

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private lemma extendPotential_smooth (h : P.Compatible t) (ht : t.Regular)
    {a : Connection (ℝ × Y) G} (ha : (1 : Bundle (ℝ × Y) G).SmoothConnectionOn ⊤ a t.domain)
    {x} (hx : x ∈ t.range) :
    P.bundle.SmoothConnectionAt ⊤ (extendPotential P t a) x := by
  have hm : ∀ᶠ y in 𝓝[univ] x, t.inv y ∈ t.domain :=
    (eventually_mem_set.mpr (ht.nhds hx)).mono fun _ hy => t.mapsTo_inv hy
  have hloc := SmoothConnectionWithin.pullWithin' (ha _ (t.mapsTo_inv hx)) (mem_univ x) uniqueDiffOnLeaves_univ t.uniqueDiffOnLeaves_domain
    (ht.smoothAt_inv hx) hm regularWithin_one
  rw [pull_one] at hloc
  exact hloc.gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ regularWithin_one h.regular_bundle.regularWithin (tubeFrame_smooth h ht hx).smoothBundleMapWithin

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ EY]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
private lemma pull_eq_of {A B : Connection X G} {z}
    (h : A (t z) = B (t z)) :
    pullWithin t.embedding t.domain A z = pullWithin t.embedding t.domain B z := by
  rw [pullWithin_apply, pullWithin_apply, h]

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private lemma potential_eq (h : P.Compatible t) (ht : t.Regular)
    {a : Connection (ℝ × Y) G} {A : Connection X G}
    {z} (hz : z ∈ t.domain)
    (he : A (t z) = extendPotential P t a (t z)) :
    P.potential t A z = a z := by
  have hF := (tubeFrame_smooth h ht (t.mapsTo hz)).of_le (show 1 ≤ (⊤:ℕ∞) from le_top)
  calc
    _ = pullWithin t.embedding t.domain (P.bundle.potential (tubeFrame P t) A) z :=
      as_pull ht A hz tubeFrame_agrees hF
    _ = pullWithin t.embedding t.domain (pullWithin t.inv univ a) z := by
      apply pull_eq_of
      exact (potentialWithin_congr_right he).trans (gaugeWithin_inv_gaugeWithin
        (mem_univ _) uniqueDiffOnLeaves_univ regularWithin_one (h.regular_bundle.of_le le_top).regularWithin hF.smoothBundleMapWithin _)
    _ = pullWithin (t.inv ∘ t.embedding) t.domain a z :=
      (pullWithin_comp hz t.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ ((ht.smoothAt_inv (t.mapsTo hz)).of_le le_top)
        ((ht.smoothOn _ hz).of_le le_top) (fun _ _ => trivial) a).symm
    _ = pullWithin id t.domain a z := by
      have e : EqOn (t.inv ∘ t.embedding) id t.domain := fun _ hz' => t.inv_embedding hz'
      rw [pullWithin_apply, pullWithin_apply, diffWithin_congr_on hz e, e hz]
    _ = _ := pullWithin_id hz t.uniqueDiffOnLeaves_domain a

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem exists_potential [CompactSpace Y]
    (h : P.Compatible t) (ht : t.Regular)
    {a : Connection (ℝ × Y) G} (ha : (1 : Bundle (ℝ × Y) G).SmoothConnectionOn ⊤ a t.domain)
    {r : ℝ} (hr : r < t.width) :
    ∃ A : Connection X G, P.bundle.SmoothConnection ⊤ A ∧
      ∀ z ∈ t.domain, |z.1| ≤ r → P.potential t A z = a z := by
  obtain ⟨A, hA, he⟩ := h.regular_bundle.exists_conn_extend (ht.compact_strip hr).isClosed
    (fun x hx => extendPotential_smooth h ht ha (by obtain ⟨z,hz,rfl⟩ := hx; exact t.mapsTo hz.1))
  exact ⟨A,hA,fun z hz hz' => potential_eq h ht hz (he _ ⟨z,⟨hz,hz'⟩,rfl⟩).self_of_nhds⟩

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem exists_potential_zero [CompactSpace Y]
    (h : P.Compatible t) (ht : t.Regular)
    {r : ℝ} (hr : r < t.width) :
    ∃ A : Connection X G, P.bundle.SmoothConnection ⊤ A ∧
      ∀ z ∈ t.domain, |z.1| ≤ r → P.potential t A z = 0 := by
  exact exists_potential (a := 0) h ht (fun _ _ => smoothConnectionWithin_one_iff.mpr smoothSectionWithin_zero) hr

end Extension

venues L EL
include EL

section Restriction

variable {P : FramedBundle X Y G} {Q : FramedBundle L Y G} {t : Tube X Y} {s : Tube L Y}
  {f : L → X} {u : L → G}

private abbrev restrictPotential (P : FramedBundle X Y G) (Q : FramedBundle L Y G)
    (f : L → X) (u : L → G) (A : Connection X G) :=
  (P.bundle.pull f).gauge Q.bundle u (Connection.pull f A)

variable (hf : Smooth ⊤ f) (hP : P.Compatible t) (hQ : Q.Compatible s)
  (hu : (P.bundle.pull f).SmoothBundleMap Q.bundle ⊤ u)

include hf hP hQ hu

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] EY [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [Model Y EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology
    Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [FiniteDimensional ℝ EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] in
private lemma restrictPotential_smoothConnection {A : Connection X G}
    (hA : P.bundle.SmoothConnection ⊤ A) :
    Q.bundle.SmoothConnection ⊤ (restrictPotential P Q f u A) := by
  intro x
  have hpull := SmoothConnectionWithin.pullWithin (hA (f x)) (mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf x)
    (fun _ _ => trivial) ((hP.regular_bundle.of_le le_top).regularWithin)
  exact hpull.gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ (hP.regular_bundle.pull hf).regularWithin hQ.regular_bundle.regularWithin (hu x)

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] in
/-- Potential is preserved by a restriction compatible with tube frames. -/
private lemma restrictPotential_potential
    (ht : t.Regular) (hs : s.Regular)
    (hsub : s.domain ⊆ t.domain)
    (he : EqOn (f ∘ s.embedding) t.embedding s.domain)
    (hfr : ∀ z ∈ s.domain, u (s z) * P.frame z = Q.frame z)
    (A : Connection X G) {z} (hz : z ∈ s.domain) :
    Q.potential s (restrictPotential P Q f u A) z = P.potential t A z := by
  let F₀ := tubeFrame P t
  let F' := u * (F₀ ∘ f)
  have he' (w) (hw : w ∈ s.domain) : f (s w) = t w := he hw
  have hag : EqOn Q.frame (F' ∘ s.embedding) s.domain := by
    intro w hw
    change _ = u (s w) * F₀ (f (s w))
    rw [he' w hw, ← hfr w hw]
    exact congrArg _ (tubeFrame_agrees (hsub hw))
  have hF : P.bundle.SmoothFrameWithin 1 F₀ univ (t z) :=
    (tubeFrame_smooth hP ht (t.mapsTo (hsub hz))).of_le le_top
  have hF' : P.bundle.SmoothFrameWithin 1 F₀ univ (f (s z)) := by rw [he' z hz]; exact hF
  have hfs : SmoothWithin 1 f univ (s z) := (hf _).of_le le_top
  have hm : MapsTo f univ univ := fun _ _ => trivial
  have hp := hF'.pull hfs hm
  have hus : (P.bundle.pull f).SmoothBundleMapWithin Q.bundle 1 u univ (s z) := (hu _).of_le le_top
  calc
    _ = pullWithin s.embedding s.domain (Q.bundle.potential F' (restrictPotential P Q f u A)) z :=
      as_pull hs _ hz hag (hus.act hp)
    _ = pullWithin s.embedding s.domain (pullWithin f univ (P.bundle.potential F₀ A)) z := by
      apply pull_eq_of
      exact (potentialWithin_gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ
        ((hP.regular_bundle.pull hf).of_le le_top).regularWithin (hQ.regular_bundle.of_le le_top).regularWithin
        hus hp (Connection.pull f A)).trans
          (potentialWithin_pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hfs hm hF' A)
    _ = pullWithin (f ∘ s.embedding) s.domain (P.bundle.potential F₀ A) z :=
      (pullWithin_comp hz s.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ hfs ((hs.smoothOn _ hz).of_le le_top)
        (fun _ _ => trivial) _).symm
    _ = pullWithin t.embedding t.domain (P.bundle.potential F₀ A) z := by
      rw [pullWithin_apply, pullWithin_apply, diffWithin_congr_on hz he, he hz,
        diffWithin_mono hz s.uniqueDiffOnLeaves_domain ((ht.smoothOn _ (hsub hz)).of_le le_top) hsub]
    _ = _ := (as_pull ht A (hsub hz) tubeFrame_agrees hF).symm

end Restriction

venues R ER
include ER

variable {P : BundleGluing L R X Y G} {g : Glue L R X Y}

omit ER [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [Model Y EY]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [FiniteDimensional ℝ EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] EY in
theorem smoothConnection_leftConn
    (h : P.Compatible g) (hg : g.Regular)
    {A : Connection X G} (hA : P.whole.bundle.SmoothConnection ⊤ A) :
    P.left.bundle.SmoothConnection ⊤ (P.leftConn g A) :=
  restrictPotential_smoothConnection hg.smooth_left h.whole h.left h.regular_left_map hA

omit ER [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ EL] [MeasurableSpace L]
    [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] in
theorem potential_leftConn
    (h : P.Compatible g) (hg : g.Regular)
    (A : Connection X G) {z} (hz : z ∈ g.leftTube.domain) :
    P.left.potential g.leftTube (P.leftConn g A) z =
      P.whole.potential g.tube A z :=
  restrictPotential_potential hg.smooth_left h.whole h.left h.regular_left_map hg.tube hg.regular_leftTube
    (fun _ hz' => (g.leftTube_dom.mp hz').1) g.left_eq h.left_frame A hz

omit EL [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [Model Y EY]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] EY in
theorem smoothConnection_rightConn
    (h : P.Compatible g) (hg : g.Regular)
    {A : Connection X G} (hA : P.whole.bundle.SmoothConnection ⊤ A) :
    P.right.bundle.SmoothConnection ⊤ (P.rightConn g A) :=
  restrictPotential_smoothConnection hg.smooth_right h.whole h.right h.regular_right_map hA

omit EL [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ ER] [MeasurableSpace R]
    [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] in
theorem potential_rightConn
    (h : P.Compatible g) (hg : g.Regular)
    (A : Connection X G) {z} (hz : z ∈ g.rightTube.domain) :
    P.right.potential g.rightTube (P.rightConn g A) z =
      P.whole.potential g.tube A z :=
  restrictPotential_potential hg.smooth_right h.whole h.right h.regular_right_map hg.tube hg.regular_rightTube
    (fun _ hz' => (g.rightTube_dom.mp hz').1) g.right_eq h.right_frame A hz

end Yamabe.Manifolds.PotentialRestriction

end
end
end OAI

namespace OAI

/-! Prescribing tubular potentials. Restricting from whole to pieces. -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

open Set

venues X EX
venues Y EY
include EX EY

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

section Extension

variable {P : FramedBundle X Y G} {t : Tube X Y}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Prescribe a smooth potential on any narrower closed strip. -/
theorem FramedBundle.Compatible.exists_potential [CompactSpace Y]
    (h : P.Compatible t) (ht : t.Regular)
    {a : Connection (ℝ × Y) G} (ha : (1 : Bundle (ℝ × Y) G).SmoothConnectionOn ⊤ a t.domain)
    {r : ℝ} (hr : r < t.width) :
    ∃ A : Connection X G, P.bundle.SmoothConnection ⊤ A ∧
      ∀ z ∈ t.domain, |z.1| ≤ r → P.potential t A z = a z :=
  PotentialRestriction.exists_potential h ht ha hr

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ EY] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem FramedBundle.Compatible.exists_potential_zero [CompactSpace Y]
    (h : P.Compatible t) (ht : t.Regular)
    {r : ℝ} (hr : r < t.width) :
    ∃ A : Connection X G, P.bundle.SmoothConnection ⊤ A ∧
      ∀ z ∈ t.domain, |z.1| ≤ r → P.potential t A z = 0 :=
  PotentialRestriction.exists_potential_zero h ht hr

end Extension

venues L EL
venues R ER
include EL ER

variable {P : BundleGluing L R X Y G} {g : Glue L R X Y}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [Model Y EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology
    Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [FiniteDimensional ℝ EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER]
    [Model R ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace
    R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] EY ER in
theorem BundleGluing.Compatible.smoothConnection_leftConn
    (h : P.Compatible g) (hg : g.Regular)
    {A : Connection X G} (hA : P.whole.bundle.SmoothConnection ⊤ A) :
    P.left.bundle.SmoothConnection ⊤ (P.leftConn g A) :=
  PotentialRestriction.smoothConnection_leftConn h hg hA

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [NormedAddCommGroup ER] [NormedSpace ℝ ER]
    [FiniteDimensional ℝ ER] [Model R ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology
    R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] ER in
theorem BundleGluing.Compatible.potential_leftConn
    (h : P.Compatible g) (hg : g.Regular)
    (A : Connection X G) {z} (hz : z ∈ g.leftTube.domain) :
    P.left.potential g.leftTube (P.leftConn g A) z =
      P.whole.potential g.tube A z :=
  PotentialRestriction.potential_leftConn h hg A hz

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [Model Y EY] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology
    Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R]
    [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] EY EL in
theorem BundleGluing.Compatible.smoothConnection_rightConn
    (h : P.Compatible g) (hg : g.Regular)
    {A : Connection X G} (hA : P.whole.bundle.SmoothConnection ⊤ A) :
    P.right.bundle.SmoothConnection ⊤ (P.rightConn g A) :=
  PotentialRestriction.smoothConnection_rightConn h hg hA

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] EL in
theorem BundleGluing.Compatible.potential_rightConn
    (h : P.Compatible g) (hg : g.Regular)
    (A : Connection X G) {z} (hz : z ∈ g.rightTube.domain) :
    P.right.potential g.rightTube (P.rightConn g A) z =
      P.whole.potential g.tube A z :=
  PotentialRestriction.potential_rightConn h hg A hz

end Yamabe.Manifolds

end

end OAI
