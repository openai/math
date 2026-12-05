module

public import OAI.Yamabe.Degree.Transfer
public import OAI.Yamabe.Gauge.DeterminantMap
public import OAI.Yamabe.Gauge.ExactCone
public import OAI.Yamabe.Degree.SignedDegree
import OAI.Yamabe.Degree.FamilyContinuity
import OAI.Yamabe.Degree.UpperCompactness

namespace OAI

/-!
# Counting persisting sheets

The local inverses on root orbits will be produced separately using the IFT.
Here we combine them to get constant finite multiplicity under perturbation.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace Yamabe.Degree.Naturality

open Yamabe.Gauge Yamabe.Manifolds Yamabe.Fredholm
open Set Function Filter
open scoped Topology ContDiff

variable {P : Type*} [TopologicalSpace P] {p : P}

/-- If a finite multisection has a local inverse at each point, upper
compactness ensures the cardinal persists. `r` limits which fibers count. -/
theorem card_persists {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {k : P → Set Z} {r : P → Prop} (hc : UpperCompact k p) (hf : (k p).Finite)
    (h : ∀ x ∈ k p, ∃ u : P → Z, Tendsto u (𝓝 p) (𝓝 x) ∧
      (∀ᶠ q in 𝓝 p, r q → u q ∈ k q) ∧
      (∀ᶠ z in 𝓝 (p,x), r z.1 → z.2 ∈ k z.1 → u z.1 = z.2)) :
    ∀ᶠ q in 𝓝 p, r q → (k q).Finite ∧ (k q).ncard = (k p).ncard := by
  have : Finite (k p) := hf
  choose u hu hk he using fun x : k p => h x x.property
  have hi : ∀ᶠ q in 𝓝 p, ∀ x y, u x q = u y q → x = y := by
    apply eventually_all.mpr; intro x
    apply eventually_all.mpr; intro y
    by_cases e : x = y
    · exact Eventually.of_forall (fun _ _ => e)
    have ne : (x : Z) ≠ y := fun hxy => e (Subtype.ext hxy)
    filter_upwards [((hu x).prodMk_nhds (hu y)).eventually
      ((continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).mp ne)] with q hq
    exact fun eq => (hq eq).elim
  have hall : ∀ᶠ q in 𝓝 p, ∀ z ∈ k q, r q → z ∈ range (fun x => u x q) := by
    -- repeat membership in the predicate
    suffices ∀ᶠ q in 𝓝 p, ∀ z ∈ k q, r q → z ∈ k q → z ∈ range (fun x => u x q) from
      this.mono fun _ hq z hz hr => hq z hz hr hz
    apply hc.eventually_forall
    intro z hz
    exact (he ⟨z,hz⟩).mono fun _ he' hr hm => ⟨_, he' hr hm⟩
  filter_upwards [hi, hall, eventually_all.mpr hk] with q hinj hq hm
  intro hr
  have : k q = range (fun x => u x q) :=
    Subset.antisymm (fun _ hz => hq _ hz hr) (range_subset_iff.mpr fun x => hm x hr)
  rw [this, ncard_range_of_injective (show Injective (fun x => u x q) from hinj),
    Nat.card_coe_set_eq]
  exact ⟨finite_range _, rfl⟩

variable {G H X Y X' Y' : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

variable {a : AffineAction G X} {a' : AffineAction H X'}
  {K : P → Set X} {K' : P → Set X'} {F : P → X → X'}

omit [LieGroup G] [CompleteSpace X] in
theorem lift_eventually {x : X} {R : P × a.OrbitSpace → Prop}
    (h : ∀ᶠ z in 𝓝 (p,x), R (z.1,a.orbitProjection z.2)) :
    ∀ᶠ z in 𝓝 (p,a.orbitProjection x), R z :=
  (IsOpenMap.id.prodMap a.isOpenMap_q).nhds_le (p,x)
    (eventually_map.mpr h)

omit [LieGroup G] [CompleteSpace X] in
/-- Quotient upper compactness plus stable local predicate. -/
theorem widespread (hc : UpperCompact (fun q => a.orbitProjection '' K q) p)
    {R : P → X → Prop} (hs : ∀ᶠ q in 𝓝 p, a.Stable (K q))
    (h : ∀ x ∈ K p, ∀ᶠ z in 𝓝 (p,x), z.2 ∈ K z.1 → ∀ g, R z.1 (a.act g z.2)) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K q, R q x := by
  have hr : ∀ᶠ q in 𝓝 p, ∀ u ∈ a.orbitProjection '' K q, ∀ x ∈ K q, a.orbitProjection x = u → R q x := by
    apply hc.eventually_forall
    rintro _ ⟨x,hx,rfl⟩
    apply lift_eventually
    filter_upwards [h x hx, continuousAt_fst.eventually hs] with z hz hs
    intro y hy e
    obtain ⟨g,rfl⟩ := a.q_eq_q.mp e.symm
    exact hz (a.inv_act_act g z.2 ▸ hs g⁻¹ hy) g
  exact hr.mono fun q hq x hx => hq _ ⟨x,hx,rfl⟩ x hx rfl

structure Descends (a : AffineAction G X) (a' : AffineAction H X') (F : X → X') : Prop where
  eq : ∀ {x y}, a.orbitProjection x = a.orbitProjection y → a'.orbitProjection (F x) = a'.orbitProjection (F y)

omit [LieGroup G] [LieGroup H] [CompleteSpace X] [CompleteSpace X'] in
theorem descends_of_equiv {F : X → X'} {ρ : G → H}
    (h : ∀ g x, F (a.act g x) = a'.act (ρ g) (F x)) :
    Descends a a' F where
  eq he := by
    obtain ⟨g,rfl⟩ := a.q_eq_q.mp he
    rw [h, a'.q_act]

omit [LieGroup G] [LieGroup H] [CompleteSpace X] [CompleteSpace X'] in
theorem Descends.sheet_iff {F : X → X'} (h : Descends a a' F)
    {k : Set X} (hk : a.Stable k) {x : X} {y : X'} :
    a.orbitProjection x ∈ sheets a k a' F y ↔ x ∈ k ∧ a'.orbitProjection (F x) = a'.orbitProjection y := by
  constructor
  · rintro ⟨z,⟨hz,e⟩,w⟩
    refine ⟨?_, (h.eq w.symm).trans e⟩
    obtain ⟨g,rfl⟩ := a.q_eq_q.mp w
    exact hk _ hz
  · exact fun he => ⟨x,he,rfl⟩

/-- Branch of the inverse on roots at `(p,x)`, unique locally modulo gauge. -/
def Branch (a : AffineAction G X) (K : P → Set X) (a' : AffineAction H X') (K' : P → Set X')
    (F : P → X → X') (p : P) (x : X) : Prop :=
  ∃ u : P × X' → X, Tendsto u (𝓝 (p,F p x)) (𝓝 x) ∧
    (∀ᶠ z in 𝓝 (p,F p x), z.2 ∈ K' z.1 →
      u z ∈ K z.1 ∧ a'.orbitProjection (F z.1 (u z)) = a'.orbitProjection z.2) ∧
    (∀ᶠ z in 𝓝 ((p,F p x),x), z.1.2 ∈ K' z.1.1 → z.2 ∈ K z.1.1 →
      a'.orbitProjection (F z.1.1 z.2) = a'.orbitProjection z.1.2 → a.orbitProjection (u z.1) = a.orbitProjection z.2)

private def fiber (a : AffineAction G X) (K : P → Set X) (a' : AffineAction H X') (F : P → X → X')
    (z : P × X') : Set a.OrbitSpace := sheets a (K z.1) a' (F z.1) z.2

omit [LieGroup H] [CompleteSpace X'] [LieGroup G] [CompleteSpace X] in
private theorem upper_fiber [T2Space a'.OrbitSpace]
    (hc : UpperCompact (fun q => a.orbitProjection '' K q) p)
    (hF : ∀ x ∈ K p, ContinuousAt (uncurry F) (p,x))
    (hd : ∀ᶠ q in 𝓝 p, Descends a a' (F q))
    (y : X') : UpperCompact (fiber a K a' F) (p,y) := by
  let S := fiber a K a' F
  have hk : UpperCompact (fun z : P × X' => a.orbitProjection '' K z.1) (p,y) :=
    hc.comp (k := fun q => a.orbitProjection '' K q) (g := Prod.fst) continuousAt_fst
  have he : (fun z : P × X' => a.orbitProjection '' K z.1 ∩ S z) = S := by
    funext z
    refine inter_eq_self_of_subset_right ?_
    rintro _ ⟨x,⟨hx,_⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  change UpperCompact S (p,y)
  rw [← he]
  apply hk.inter
  rintro _ ⟨x,hx,rfl⟩ hn
  have hne : a'.orbitProjection (F p x) ≠ a'.orbitProjection y := fun e => hn ⟨x,⟨hx,e⟩,rfl⟩
  apply lift_eventually
  have hevent : ∀ᶠ z in 𝓝 ((p,y),x), a'.orbitProjection (F z.1.1 z.2) ≠ a'.orbitProjection z.1.2 :=
    ((a'.continuous_q.continuousAt.comp
      ((hF x hx).comp (x := ((p,y),x))
        (f := fun z : (P × X') × X => (z.1.1,z.2))
        (continuousAt_fst.fst.prodMk_nhds continuousAt_snd))).ne_iff_eventually_ne
      (a'.continuous_q.continuousAt.comp continuousAt_fst.snd)).mp hne
  filter_upwards [hevent, continuousAt_fst.fst.eventually hd] with z hz hq
  rintro ⟨w,⟨_,eq⟩,ew⟩
  exact hz ((hq.eq ew.symm).trans eq)

omit [LieGroup G] [LieGroup H] [CompleteSpace X] [CompleteSpace X'] in
/-- The topological part of the persistence proof. A branch
through each point at the reference parameter ensures that if
root orbits are covered with uniform multiplicity, this remains
so under perturbation. -/
theorem covers_persists [T2Space a.OrbitSpace] [T2Space a'.OrbitSpace] {d : ℕ}
    (hc : UpperCompact (fun q => a.orbitProjection '' K q) p)
    (hc' : UpperCompact (fun q => a'.orbitProjection '' K' q) p)
    (hs : ∀ᶠ q in 𝓝 p, a.Stable (K q)) (hs' : ∀ᶠ q in 𝓝 p, a'.Stable (K' q))
    (hF : ∀ x ∈ K p, ContinuousAt (uncurry F) (p,x))
    (hd : ∀ᶠ q in 𝓝 p, Descends a a' (F q))
    (hb : ∀ x ∈ K p, Branch a K a' K' F p x)
    (hcov : Covers a (K p) a' (K' p) (F p) d) :
    ∀ᶠ q in 𝓝 p, Covers a (K q) a' (K' q) (F q) d := by
  apply widespread hc' hs'
  intro y hy
  let S := fiber a K a' F
  suffices hev : ∀ᶠ z in 𝓝 (p,y), z.2 ∈ K' z.1 →
      (S z).Finite ∧ (S z).ncard = (S (p,y)).ncard by
    filter_upwards [hev] with z hz
    intro hmem g
    simpa only [S, fiber, sheets, a'.q_act] using
      (show (S z).Finite ∧ (S z).ncard = d from
        ⟨(hz hmem).1, (hz hmem).2.trans (hcov y hy).2⟩)
  refine card_persists (r := fun z => z.2 ∈ K' z.1)
    (upper_fiber hc hF hd y) (hcov y hy).1 ?_
  rintro _ ⟨x,⟨hx,e⟩,rfl⟩
  obtain ⟨g,hg⟩ := a'.q_eq_q.mp e.symm
  obtain ⟨u,hu,hm,he⟩ := hb x hx
  let T (z : P × X') := (z.1, a'.act g z.2)
  have ht : Tendsto T (𝓝 (p,y)) (𝓝 (p,F p x)) := by
    change a'.act g y = F p x at hg
    rw [← hg]
    exact continuousAt_fst.prodMk_nhds
      ((a'.continuous_act_const g).continuousAt.comp continuousAt_snd)
  refine ⟨a.orbitProjection ∘ u ∘ T, a.continuous_q.continuousAt.tendsto.comp (hu.comp ht), ?_, ?_⟩
  · filter_upwards [ht.eventually hm, continuousAt_fst.eventually hs'] with z hz hs
    intro hmem
    have w := hz (hs g hmem)
    exact ⟨_,⟨w.1,w.2.trans (a'.q_act g z.2)⟩,rfl⟩
  · apply lift_eventually
    filter_upwards [
      ((ht.comp (continuousAt_fst (p := ((p,y),x)))).prodMk_nhds continuousAt_snd).eventually he,
      continuousAt_fst.fst.eventually (hd.and (hs.and hs'))] with z hz hall
    intro hmem hsheet
    obtain ⟨hm,eq⟩ := (hall.1.sheet_iff hall.2.1).mp hsheet
    exact hz (hall.2.2 g hmem) hm (eq.trans (a'.q_act g _).symm)

/-! ## Signed counting once transverse -/

variable {b : SmoothRepresentation G Y} {f : X → Y} {k : Set X} {o : OrientationField a f}
  {b' : SmoothRepresentation H Y'} {f' : X' → Y'} {k' : Set X'} {o' : OrientationField a' f'}
  {φ : X → X'} {d : ℕ}

/-- Fiberwise sign matching: enough to check this for one
representative, thanks to equivariance. -/
def Tracks (a : AffineAction G X) (f : X → Y) (o : OrientationField a f)
    (a' : AffineAction H X') (f' : X' → Y') (o' : OrientationField a' f') (k' : Set X')
    (φ : X → X') (x : X) : Prop :=
  ∃ z, a.orbitProjection x = a.orbitProjection z ∧ φ z ∈ k' ∧ Surjective (fderiv ℝ f z) ∧
    weight a f o z = weight a' f' o' (φ z)

omit [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace Y] [CompleteSpace X] in
theorem regular_tracks (hv : OrientedEquation a b f k o)
    (ht : ∀ x ∈ k, Tracks a f o a' f' o' k' φ x) :
    RegularZero f k := by
  intro x hx
  obtain ⟨z,e,_,hz,_⟩ := ht x hx
  obtain ⟨g,rfl⟩ := a.q_eq_q.mp e
  exact (hv.equiv.iso g x).quasi.surjective_iff.mpr hz

theorem count_tracks (hv : OrientedEquation a b f k o) (hv' : OrientedEquation a' b' f' k' o')
    (ht : ∀ x ∈ k, Tracks a f o a' f' o' k' φ x)
    (hd : Descends a a' φ) (hc : Covers a k a' k' φ d)
    (hr' : RegularZero f' k')
    (hf : (a.orbitProjection '' k).Finite) (hf' : (a'.orbitProjection '' k').Finite) :
    signedCount a f k o = d * signedCount a' f' k' o' := by
  classical
  let T (q : a.OrbitSpace) := a'.orbitProjection (φ (Quotient.out q))
  let w (q : a.OrbitSpace) := weight a f o (Quotient.out q)
  let w' (q : a'.OrbitSpace) := weight a' f' o' (Quotient.out q)
  have t (x) : T (a.orbitProjection x) = a'.orbitProjection (φ x) := hd.eq (Quotient.out_eq _)
  have tm : ∀ q ∈ hf.toFinset, T q ∈ hf'.toFinset ∧ w q = w' (T q) := by
    simp only [Finite.mem_toFinset]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,e,hz,_,hw⟩ := ht x hx
    have hz0 : z ∈ k := by
      obtain ⟨g,rfl⟩ := a.q_eq_q.mp e
      exact hv.stable g hx
    rw [e, t]
    exact ⟨⟨_,hz,rfl⟩,
      (hv.weight_eq (regular_tracks hv ht) hz0 (Quotient.out_eq _)).trans
        (hw.trans (hv'.weight_eq hr' hz (Quotient.out_eq _)).symm)⟩
  unfold signedCount
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf']
  change ∑ q ∈ hf.toFinset, w q = _ * ∑ q ∈ hf'.toFinset, w' q
  rw [Finset.sum_congr rfl (fun q hq => (tm q hq).2),
    ← Finset.sum_fiberwise_of_maps_to' (fun q hq => (tm q hq).1) w',
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u hu
  obtain ⟨y,hy,rfl⟩ := hf'.mem_toFinset.mp hu
  have hset : (({q ∈ hf.toFinset | T q = a'.orbitProjection y} : Finset a.OrbitSpace) : Set _) = sheets a k a' φ y := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,e⟩
      exact ⟨x,⟨hx,(t x).symm.trans e⟩,rfl⟩
    · rintro ⟨x,⟨hx,e⟩,rfl⟩
      exact ⟨⟨_,hx,rfl⟩,(t x).trans e⟩
  rw [Finset.sum_const, ← ncard_coe_finset, hset, (hc y hy).2, nsmul_eq_mul]

end Yamabe.Degree.Naturality

end

/-!
## Persist quasi-isomorphism, orientation, and sheets in a family

This core of the argument takes the necessary slice geometry as input.
-/

@[expose] public noncomputable section
namespace Yamabe.Degree.Naturality

open Yamabe.Gauge Yamabe.Manifolds Yamabe.Fredholm
open Set Function Filter
open scoped Topology ContDiff

variable {G H X Y X' Y' : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable (a : AffineAction G X) (b : SmoothRepresentation G Y)
  (f : P → X → Y) (K : P → Set X) (o : ∀ p, OrientationField a (f p))
  (a' : AffineAction H X') (b' : SmoothRepresentation H Y')
  (g : P → X' → Y') (K' : P → Set X') (o' : ∀ p, OrientationField a' (g p))
  (ρ : G →G H) (F : P → X → X') (A : X → Y →L[ℝ] Y') (d : ℕ)

/-- Holds after we lift the perturbation family. -/
structure Perturbs : Prop where
  source : ∀ᶠ p in 𝓝 0, OrientedFamilyAt a b f K o p
  target : ∀ᶠ p in 𝓝 0, OrientedFamilyAt a' b' g K' o' p
  base : Transfer a b (f 0) (K 0) a' b' (g 0) (K' 0) ρ (F 0) A d
  aligned : Matches a (f 0) (K 0) a' (g 0) (F 0) A (o 0) (o' 0)
  equiv : ∀ p u x, F p (a.act u x) = a'.act (ρ u) (F p x)
  sm : ∀ x ∈ K 0, ∀ᶠ w in 𝓝 (0,x), ContDiffAt ℝ ∞ (uncurry F) w
  comm : ∀ x ∈ K 0, ∀ᶠ w in 𝓝 (0,x), g w.1 (F w.1 w.2) = A w.2 (f w.1 w.2)
  sf : ∀ x ∈ K 0, ContDiffAt ℝ ∞ (uncurry f) (0,x)
  sg : ∀ x ∈ K' 0, ContDiffAt ℝ ∞ (uncurry g) (0,x)

def orbit (ξ : Lie G) : X → X := a.act (Lie.exp G ξ)

structure Geometry : Prop where
  t2 : T2Space a.OrbitSpace
  orbit_smooth : ∀ x, ContDiffAt ℝ ∞ (uncurry (orbit a)) (0,x)
  orbit_zero : ∀ x, orbit a 0 x = x
  project : ∀ x, a.Free x → ∃ (B : X →L[ℝ] Lie G) (s : X → X),
    (∀ ξ, B (a.velocity x ξ) = ξ) ∧ Tendsto s (𝓝 x) (𝓝 x) ∧
    ∀ᶠ y in 𝓝 x, a.orbitProjection y = a.orbitProjection (s y) ∧ B (s y) = B x
  transport : ∀ x, a.Free x → ∃ τ : X × X → Lie G,
    Tendsto τ (𝓝 (x,x)) (𝓝 0) ∧
    ∀ᶠ z in 𝓝 (x,x), a.orbitProjection z.1 = a.orbitProjection z.2 → z.1 = orbit a (τ z) z.2

def GaugeRule : Prop :=
  ∀ (φ : X → X'), (∀ u z, φ (a.act u z) = a'.act (ρ u) (φ z)) →
    ∀ x, DifferentiableAt ℝ φ x →
      ∀ ξ, ∃ η, a'.velocity (φ x) η = fderiv ℝ φ x (a.velocity x ξ)

def FiniteRule : Prop :=
  ∀ {φ : X → Y} {u : OrientationField a φ} {k}, OrientedEquation a b φ k u → RegularZero φ k →
    (a.orbitProjection '' k).Finite

variable {a b f K o a' b' g K' o' ρ F A d}

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
theorem intertwine (rule : GaugeRule a a' ρ)
    {f : X → Y} {g : X' → Y'} {F : X → X'} {x : X}
    (he : ∀ u z, F (a.act u z) = a'.act (ρ u) (F z))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (F x))
    (hF : DifferentiableAt ℝ F x) (hA : DifferentiableAt ℝ A x)
    (hc : ∀ᶠ z in 𝓝 x, g (F z) = A z (f z)) (hx : f x = 0) :
    OperatorPair.Intertwines (linearization a f x) (linearization a' g (F x)) (fderiv ℝ F x) (A x) where
  gauge := rule F he x hF
  square v := by
    have e := (hg.hasFDerivAt.comp x hF.hasFDerivAt).unique
      ((hA.hasFDerivAt.clm_apply hf.hasFDerivAt).congr_of_eventuallyEq hc)
    have w := DFunLike.congr_fun e v
    simpa [linearization, hx] using w

namespace Perturbs

variable (h : Perturbs a b f K o a' b' g K' o' ρ F A d)
include h

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y']
    in
private theorem nearby (rule : GaugeRule a a' ρ) {x} (hx : x ∈ K 0) :
    ∀ᶠ w in 𝓝 (0,x), w.2 ∈ K w.1 →
      F w.1 w.2 ∈ K' w.1 ∧
      OperatorPair.Intertwines (linearization a (f w.1) w.2) (linearization a' (g w.1) (F w.1 w.2))
        (fderiv ℝ (F w.1) w.2) (A w.2) := by
  have tm : Tendsto (fun w => (w.1,F w.1 w.2)) (𝓝 (0,x)) (𝓝 (0,F 0 x)) :=
    continuousAt_fst.prodMk_nhds (h.sm _ hx).self_of_nhds.continuousAt
  filter_upwards [continuousAt_fst.eventually h.source,
    continuousAt_fst.eventually h.target, (h.comm x hx).eventually_nhds,
    h.sm x hx, continuousAt_snd.eventually (h.base.smooth_op _ hx),
    tm.eventually (h.target.self_of_nhds.isol_joint _ (h.base.maps hx))]
    with w hs ht hc hm ha hy hw
  have zero := hs.zero _ hw
  have hy' := hy (by rw [hc.self_of_nhds, zero, map_zero])
  refine ⟨hy', intertwine rule (h.equiv _) (hs.soundAt hw).familyC.differentiableAt
    (ht.soundAt hy').familyC.differentiableAt
    (SmoothFamilyAt.of_contDiffAt hm).differentiableAt
    (ha.differentiableAt (by decide)) ?_ zero⟩
  exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually hc

omit [CompleteSpace P] in
/-- Near each root of the initial source problem, at nearby roots in
the perturbed family we retain a quasi-isomorphism and moreover the sign of
the induced map is retained (computed in the given problem orientations).
Thus we can pull transversality and sign weight back from the target. -/
private theorem sign (rule : GaugeRule a a' ρ) {x} (hx : x ∈ K 0) :
    ∀ᶠ w in 𝓝 (0,x), w.2 ∈ K w.1 → RegularZero (g w.1) (K' w.1) →
      F w.1 w.2 ∈ K' w.1 ∧ Surjective (fderiv ℝ (f w.1) w.2) ∧
      weight a (f w.1) (o w.1) w.2 = weight a' (g w.1) (o' w.1) (F w.1 w.2) := by
  have hs := h.source.self_of_nhds
  have ht := h.target.self_of_nhds
  have hm := SmoothFamilyAt.of_contDiffAt (h.sm x hx).self_of_nhds
  have tm : Tendsto (fun w => (w.1,F w.1 w.2)) (𝓝 (0,x)) (𝓝 (0,F 0 x)) :=
    continuousAt_fst.prodMk_nhds hm.2.1
  have ta : Tendsto (fun w => A w.2) (𝓝 ((0:P),x)) (𝓝 (A x)) :=
    (h.base.smooth_op _ hx).self_of_nhds.continuousAt.tendsto.comp continuousAt_snd
  have hy := h.base.maps hx
  have ls := (hs.soundAt hx).plim
  have lt := (ht.soundAt hy).plim.comp tm
  have hq := h.base.quasi _ hx
  have hp := hs.valid.linearization_free hx
  have hr := ht.valid.linearization_free hy
  let L := 𝓝[{w : P × X | w.2 ∈ K w.1}] (0,x)
  have le : L ≤ 𝓝 (0,x) := nhdsWithin_le_nhds

  have hxL : ∀ᶠ w in L, w.2 ∈ K w.1 := self_mem_nhdsWithin
  have near := (h.nearby rule hx).filter_mono le
  have src := (continuousAt_fst.eventually h.source).filter_mono le
  have tgt := (continuousAt_fst.eventually h.target).filter_mono le
  have eve : ∀ᶠ w in L,
      (linearization a (f w.1) w.2).Free ∧ (linearization a' (g w.1) (F w.1 w.2)).Free ∧
      OperatorPair.QuasiIso (linearization a (f w.1) w.2) (linearization a' (g w.1) (F w.1 w.2))
        (fderiv ℝ (F w.1) w.2) (A w.2) := by
    have ev := hq.eventually hp hr ls.tends lt.tends hm.2.2 ta
    filter_upwards [ev.filter_mono le,near,hxL,src,tgt] with w eq nh xm s t
    have a := s.valid.linearization_free xm
    have b := t.valid.linearization_free (nh xm).1
    exact ⟨a,b,eq a b (nh xm).2⟩
  have lm := hq.pairOrientationLimit_quasiTransport hp hr (ls.mono le) (lt.mono le).tends
    (hm.2.2.tendsto.mono_left le) (ta.mono_left le) eve
  have aligned := lm.eventually_eq_iff (lt.mono le)
  refine eventually_nhdsWithin_iff.mp ?_
  filter_upwards [eve, aligned, near, hxL, src] with w q eq nh xm s reg
  have sur := q.2.2.surjective_iff.mpr (reg _ (nh xm).1)
  refine ⟨(nh xm).1, sur, ?_⟩
  have sign := q.2.2.crossSign_quasiTransport q.1 q.2.1 (s.soundAt xm).index sur (o _ _)
  exact congrArg (fun u : ℤˣ => (u : ℤ))
    (sign.symm.trans (congrArg _ (eq.mpr (h.aligned _ hx))))

omit [CompleteSpace P] in
private theorem tracks (rule : GaugeRule a a' ρ) :
    ∀ᶠ p in 𝓝 0, ∀ x ∈ K p, RegularZero (g p) (K' p) →
      Tracks a (f p) (o p) a' (g p) (o' p) (K' p) (F p) x := by
  refine widespread h.source.self_of_nhds.upper (h.source.mono fun _ s => s.stable) ?_
  intro x hx
  filter_upwards [h.sign rule hx] with w hw xm u reg
  exact ⟨w.2,a.q_act u _,hw xm reg⟩

omit [CompleteSpace Y] [CompleteSpace Y'] [CompleteSpace P] [CompleteSpace X] [CompleteSpace X']
    in
private theorem desc (p : P) : Descends a a' (F p) :=
  descends_of_equiv (ρ := fun u => ρ u) (h.equiv p)

/-- Local branches from the inverse germ. In a slice we can uniquely
solve for a preimage and intervening small gauge. The slice geometry lets
us conclude uniqueness on nearby root orbits. -/
private theorem branch (ga : Geometry a) (ga' : Geometry a') {x} (hx : x ∈ K 0) :
    Branch a K a' K' F 0 x := by
  let y := F 0 x
  have hy : y ∈ K' 0 := h.base.maps hx
  have hs := h.source.self_of_nhds
  have ht := h.target.self_of_nhds
  have hp := hs.valid.linearization_free hx
  have hq := ht.valid.linearization_free hy
  have quasi := h.base.quasi x hx
  obtain ⟨B,s,hB,ts,es⟩ := ga.project x (hs.free _ hx)
  obtain ⟨r,hr⟩ := quasi.rightInverse_cokernelCone hq.fredholm
  have oz : ∀ᶠ q in 𝓝 0, ∀ z, g q z = 0 → ∀ ξ, g q (orbit a' ξ z) = 0 := by
    filter_upwards [h.target] with q valid z hz ξ
    rw [orbit, valid.equiv, hz, map_zero]
  have dor : DifferentiableAt ℝ (fun ξ => orbit a' ξ y) 0 :=
    ((ga'.orbit_smooth y).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by decide)
  have cF := (h.sm _ hx).self_of_nhds
  obtain ⟨u,tu,eu,un⟩ := PerturbationLift.inverse_germ f g F A (orbit a')
    (linearization a (f 0) x) (linearization a' (g 0) y) 0 x y B (hs.zero _ hx) rfl
    (h.sf x hx) (h.sg y hy) cF (h.base.smooth_op _ hx).self_of_nhds
    (ga'.orbit_smooth _) (ga'.orbit_zero _) oz (h.comm _ hx) hp hq
    (hs.soundAt hx).familyC.differentiableAt.hasFDerivAt
    (ht.soundAt hy).familyC.differentiableAt.hasFDerivAt
    dor.hasFDerivAt quasi hB r hr
  refine ⟨u,tu,?_,?_⟩
  · filter_upwards [continuousAt_fst.eventually h.target, eu,
      (continuousAt_fst.prodMk_nhds tu).eventually (hs.isol_joint _ hx)]
      with w t ew isol hw
    obtain ⟨zero,ξ,e⟩ := ew (t.zero _ hw)
    exact ⟨isol zero, by rw [e,orbit,a'.q_act]⟩
  · obtain ⟨τ,tτ,eτ⟩ := ga'.transport y (ht.free _ hy)
    let base := (((0:P),y),x)
    let m (w : (P × X') × X) := (F w.1.1 (s w.2),w.1.2)
    have t : Tendsto (fun w => s w.2) (𝓝 base) (𝓝 x) :=
      ts.comp continuousAt_snd
    have tm : Tendsto m (𝓝 base) (𝓝 (y,y)) :=
      (cF.continuousAt.tendsto.comp (continuousAt_fst.fst.prodMk_nhds t)).prodMk_nhds
        continuousAt_fst.snd
    have uniq := (continuousAt_fst.prodMk_nhds
      (t.prodMk_nhds (tτ.comp tm))).eventually un
    filter_upwards [uniq, tm.eventually eτ, continuousAt_snd.eventually es,
      continuousAt_fst.fst.eventually h.source] with w uniq tr sw valid _ xm e
    have eq : a'.orbitProjection (F w.1.1 (s w.2)) = a'.orbitProjection w.1.2 :=
      ((h.desc _).eq sw.1.symm).trans e
    have smem : s w.2 ∈ K w.1.1 := by
      obtain ⟨g,hg⟩ := a.q_eq_q.mp sw.1
      rw [←hg]
      exact valid.stable _ xm
    exact (congrArg a.orbitProjection (uniq (valid.zero _ smem) (tr eq) sw.2).symm).trans sw.1.symm

theorem conclude (ga : Geometry a) (ga' : Geometry a')
    (rule : GaugeRule a a' ρ) (fin : FiniteRule a b) (fin' : FiniteRule a' b')
    (trans : ∃ᶠ p in 𝓝 0, RegularZero (g p) (K' p)) :
    degree a b (f 0) (K 0) (o 0) = d * degree a' b' (g 0) (K' 0) (o' 0) := by
  have := ga.t2
  have := ga'.t2
  have cov := covers_persists h.source.self_of_nhds.upper h.target.self_of_nhds.upper
    (h.source.mono fun _ v => v.stable) (h.target.mono fun _ v => v.stable)
    (fun x hx => (h.sm x hx).self_of_nhds.continuousAt)
    (Eventually.of_forall h.desc)
    (fun _ hx => h.branch ga ga' hx) h.base.covers
  obtain ⟨p,reg,s,t,e,e',cover,tr⟩ := (trans.and_eventually
    (h.source.and (h.target.and ((eventually_degree_eq h.source).and
      ((eventually_degree_eq h.target).and (cov.and (h.tracks rule))))))).exists
  have rs := regular_tracks s.valid (fun x hx => tr x hx reg)
  rw [← e, ← e', s.valid.degree_eq rs, t.valid.degree_eq reg]
  exact count_tracks s.valid t.valid (fun x hx => tr x hx reg)
    (h.desc p) cover reg (fin s.valid rs) (fin' t.valid reg)

end Perturbs
end Yamabe.Degree.Naturality

end

end OAI
