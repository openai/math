module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Cocycle
public import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Curves.Integrals.LocalSolve
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Gluing primitives

`glue`: local primitives, compatible (differences locally constant on overlaps),
give a cocycle, by Curves.LocalSolve. No continuity required. Also shrinking
centered charts and continuity of developing along paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Curves (πpath)
open Topology Filter Set

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup A]

lemma glue [LocallyPathConnectedSpace X] {ι : Type*} {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (f : ι → X → A)
    (compat : ∀ i j x, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, f i y - f i x = f j y - f j x) :
    ∃ c, ∀ i, Primitive c (U i) (f i) := by
  let ok (g : X → A) x := ∀ i, x ∈ U i → ∀ᶠ y in 𝓝 x, g y - g x = f i y - f i x
  have sol i x (hx : x ∈ U i) (a : A) :
      ok (fun y => f i y + a) x := by
    intro j hj
    simpa only [add_sub_add_right_eq_sub] using compat i j x hx hj
  let s : Curves.LocalSolve X (fun _ => A) := {
    ok
    domains := by
      intro x V hV hx
      obtain ⟨i,hi⟩ := cover x
      obtain ⟨W,⟨hW,hxW,hp⟩,hsub⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
        ((hV.inter (ho i)).mem_nhds ⟨hx,hi⟩)
      refine ⟨W,hxW,hW,hsub.trans inter_subset_left,?_,?_⟩
      · intro y _ a
        exact ⟨fun z => f i z + (-f i y + a), fun z hz => sol i z (hsub hz).2 _, by simp⟩
      · intro g h hg hh y hy hy' z hz
        let : TopologicalSpace A := ⊥
        have : DiscreteTopology A := ⟨rfl⟩
        have : ContinuousOn (fun t => g t - h t) W := by
          intro t ht
          apply ContinuousAt.continuousWithinAt
          refine (continuousAt_const (y := g t - h t)).congr ?_
          filter_upwards [hg t ht i (hsub ht).2, hh t ht i (hsub ht).2] with u h₁ h₂
          exact (sub_eq_sub_iff_sub_eq_sub.mpr (h₁.trans h₂.symm)).symm
        simpa [hy', sub_eq_zero] using hp.isConnected.isPreconnected.constant this hz hy
  }
  have loc i x y (p : Path x y) (hp : range p ⊆ U i) a :
      s.transport (.mk p) a = f i y - f i x + a := by
    have h := s.transport_solution (f := fun z => f i z + (-f i x + a))
      p (ho i) (range_subset_iff.mp hp) (fun z hz => sol i z hz _)
    simpa [sub_eq_add_neg, add_assoc] using h
  have tr : ∀ x y (p : πpath x y) a, s.transport p a = a + s.transport p 0 := by
    apply Curves.path_induction
    · intro x y z p q hp hq a
      rw [s.transport_trans, s.transport_trans, hq, hp a, hq (s.transport p 0), add_assoc]
    · intro x
      obtain ⟨i,hx⟩ := cover x
      exact ⟨_, (ho i).mem_nhds hx, fun y z p hp a => by
        rw [loc i y z p hp, loc i y z p hp, add_zero, add_comm]⟩
  refine ⟨⟨fun p => s.transport p 0, fun p q => by rw [s.transport_trans]; exact tr ..⟩,
    fun i x y p hp => ?_⟩
  exact (loc i x y p hp 0).trans (add_zero _)

namespace Primitive

variable {c d : Cocycle X A} {U V : Set X} {f g : X → A} {x : X}

lemma mono (h : Primitive c U f) (hsub : V ⊆ U) : Primitive c V f :=
  fun _ _ p hp => h p (hp.trans hsub)

lemma congr (h : Primitive c U f) (he : EqOn f g U) : Primitive c U g := by
  intro x y p hp
  rw [h p hp, he (hp p.source_mem_range), he (hp p.target_mem_range)]

lemma unique (hf : Primitive c U f) (hg : Primitive c U g) (hp : IsPathConnected U)
    (hx : x ∈ U) (he : f x = g x) : EqOn f g U := by
  intro y hy
  obtain ⟨p,h⟩ := hp.joinedIn _ hx _ hy
  have hsub := range_subset_iff.mpr h
  simpa [he] using (hf p hsub).symm.trans (hg p hsub)

lemma add_const (hf : Primitive c U f) (a : A) : Primitive c U (fun x => f x + a) :=
  fun _ _ p hp => by simpa using hf p hp

lemma sub_const (hf : Primitive c U f) (a : A) : Primitive c U (fun x => f x - a) :=
  fun _ _ p hp => by simpa using hf p hp

lemma eventually_eq [LocallyPathConnectedSpace X] (hf : Primitive c U f)
    (hg : Primitive c V g) (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 x) (he : f x = g x) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨W,⟨hW,hp⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp
    (inter_mem hu hv)
  have h := (hf.mono (hsub.trans inter_subset_left)).unique
    (hg.mono (hsub.trans inter_subset_right)) hp (mem_of_mem_nhds hW) he
  exact eventually_of_mem hW fun _ hy => h hy

lemma eventually_delta [LocallyPathConnectedSpace X] (hf : Primitive c U f)
    (hg : Primitive c V g) (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, f y - f x = g y - g x :=
  (hf.sub_const _).eventually_eq (hg.sub_const _) hu hv (by simp)

lemma add (hf : Primitive c U f) (hg : Primitive d U g) :
    Primitive (c+d) U (fun x => f x + g x) := by
  intro x y p hp
  rw [Cocycle.add_ev,hf p hp,hg p hp]
  beta_reduce
  abel

lemma sub (hf : Primitive c U f) (hg : Primitive d U g) :
    Primitive (c-d) U (fun x => f x - g x) := by
  intro x y p hp
  rw [Cocycle.sub_ev,hf p hp,hg p hp]
  beta_reduce
  abel

lemma cob (U : Set X) (f : X → A) : Primitive (.cob f) U f :=
  fun _ _ _ _ => rfl

lemma zero : Primitive (0 : Cocycle X A) U (fun _ => 0) :=
  fun _ _ _ _ => (sub_self _).symm

lemma map {A' F : Type*} [AddCommGroup A'] [FunLike F A A'] [AddMonoidHomClass F A A']
    (h : Primitive c U f) (φ : F) :
    Primitive (c.map φ) U (fun x => φ (f x)) := by
  intro x y p hp
  rw [Cocycle.map_ev,h p hp,map_sub]

lemma pull {Y : Type*} [TopologicalSpace Y] (h : Primitive c U f)
    {φ : C(Y,X)} {s : Set Y} (hs : MapsTo φ s U) :
    Primitive (c.pull φ) s (fun y => f (φ y)) := by
  intro x y p hp
  exact h (p.map φ.continuous) (range_subset_iff.mpr fun t => hs (hp (mem_range_self t)))

lemma smul {R : Type*} [DistribSMul R A] (h : Primitive c U f) (a : R) :
    Primitive (a • c) U (fun x => a • f x) := by
  intro x y p hp
  rw [Cocycle.smul_ev,h p hp,smul_sub]

lemma iff_pull_eq : Primitive c U f ↔
    c.pull (⟨_, continuous_subtype_val⟩ : C(U,X)) = .cob (U.domRestrict f) := by
  constructor
  · intro h
    ext x y p
    induction p with | mk p =>
      exact h (p.map continuous_subtype_val) (range_subset_iff.mpr fun t => (p t).prop)
  · intro h x y p hp
    lift x to U using hp p.source_mem_range
    lift y to U using hp p.target_mem_range
    let q : Path x y :=
      ⟨⟨fun t => ⟨p t, hp (mem_range_self t)⟩, p.continuous.subtype_mk _⟩,
        Subtype.ext p.source, Subtype.ext p.target⟩
    exact congrArg (fun c : Cocycle U A => c.ev (.mk q)) h

end Primitive

lemma Cocycle.local_ext {c d : Cocycle X A}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ ⦃y z⦄ (p : Path y z), range p ⊆ U → c.ev (.mk p) = d.ev (.mk p)) :
    c = d :=
  ext (Curves.path_induction (fun _ _ p => c.ev p = d.ev p) (by simp +contextual) h _ _)

lemma Primitive.of_local {c : Cocycle X A} {U : Set X} {f : X → A}
    (h : ∀ x ∈ U, ∃ V ∈ 𝓝 x, Primitive c (U ∩ V) f) :
    Primitive c U f := by
  apply iff_pull_eq.mpr
  apply Cocycle.local_ext
  intro x
  obtain ⟨V,hV,h⟩ := h _ x.prop
  refine ⟨_, continuous_subtype_val.continuousAt hV, fun y z p hp => ?_⟩
  exact h (p.map continuous_subtype_val)
    (range_subset_iff.mpr fun t => ⟨(p t).prop,hp (mem_range_self t)⟩)

lemma Cocycle.primitive_of_simply (c : Cocycle X A) {U : Set X} (h : IsSimplyConnected U) :
    ∃ f, Primitive c U f := by
  classical
  have := h.simplyConnectedSpace
  obtain ⟨x⟩ : Nonempty U := inferInstance
  let r := c.pull (⟨_, continuous_subtype_val⟩ : C(U,X))
  obtain ⟨f,hf,-⟩ := r.cob_of_loop (x := x) (fun p => by rw [Subsingleton.elim p (.refl x)]; simp)
  refine ⟨fun x => if hx : x ∈ U then f ⟨x,hx⟩ else 0, Primitive.iff_pull_eq.mpr ?_⟩
  change r = _
  rw [← hf]
  congr
  funext y
  change f y = if h : y.val ∈ U then f ⟨y.val, h⟩ else 0
  rw [dite_eq_left y.property]

/-- Continuous choice of root on a connected set is unique. -/
lemma eq_of_pow_eq {s : Set X} (hs : IsPreconnected s) {k : ℕ} (hk : 0 < k)
    {f g : X → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hne : ∀ y ∈ s, g y ≠ 0) (h : ∀ y ∈ s, f y ^ k = g y ^ k)
    {x} (hx : x ∈ s) (he : f x = g x) : EqOn f g s := by
  let r y := f y / g y
  have hb : (r '' s).Finite := by
    apply (Polynomial.nthRootsFinset k (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨y,hy,rfl⟩
    refine (Polynomial.mem_nthRootsFinset hk 1).mpr ?_
    rw [show r y = _ from rfl, div_pow, h y hy, div_self (pow_ne_zero _ (hne y hy))]
  have hc := (hs.image r (hf.div hg hne)).isDiscrete_iff_subsingleton.mp hb.isDiscrete
  intro y hy
  have : r y = r x := hc (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
  unfold r at this
  rwa [he, div_self (hne x hx), div_eq_one_iff_eq (hne y hy)] at this

lemma source_homeomorphic (e : OpenPartialHomeomorph X ℂ)
    {r} (hr : 0 < r) (ht : e.target = Metric.ball 0 r) :
    Nonempty (e.source ≃ₜ ℂ) := by
  let u : OpenPartialHomeomorph ℂ ℂ := .univBall 0 r
  exact ⟨e.toHomeomorphSourceTarget.trans <|
    (Homeomorph.setCongr (ht.trans (OpenPartialHomeomorph.univBall_target 0 hr).symm)).trans <|
    u.toHomeomorphSourceTarget.symm.trans <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source 0 r)).trans <|
    Homeomorph.Set.univ _⟩

lemma source_simply (e : OpenPartialHomeomorph X ℂ)
    {r} (hr : 0 < r) (ht : e.target = Metric.ball 0 r) :
    IsSimplyConnected e.source :=
  have := (source_homeomorphic e hr ht).some.contractibleSpace
  inferInstanceAs (SimplyConnectedSpace _)

lemma source_path (e : OpenPartialHomeomorph X ℂ)
    {r} (hr : 0 < r) (ht : e.target = Metric.ball 0 r)
    {s : Set X} (hs : s.Countable) : IsPathConnected (e.source ∩ sᶜ) := by
  obtain ⟨u⟩ := source_homeomorphic e hr ht
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← u.symm.isPathConnected_preimage, preimage_compl, preimage_compl]
  apply Set.Countable.isPathConnected_compl_of_one_lt_rank _
    ((hs.preimage Subtype.val_injective).preimage u.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  simp

variable {B : Profile}

namespace Centered

variable {c : Cocycle B.X ℂ} {x : B.X} {e g : OpenPartialHomeomorph B.X ℂ}

lemma nhds (h : Centered B c x e) : e.source ∈ 𝓝 x :=
  e.open_source.mem_nhds h.mem

lemma symm_zero (h : Centered B c x e) : e.symm 0 = x := by
  rw [← h.zero,e.left_inv h.mem]

lemma target (h : Centered B c x e) : (0 : ℂ) ∈ e.target :=
  h.zero ▸ e.map_source h.mem

lemma disk (h : Centered B c x e) {U : Set B.X} (hu : U ∈ 𝓝 x) :
    ∃ w : OpenPartialHomeomorph B.X ℂ, Centered B c x w ∧
      w.source ⊆ e.source ∩ U ∧ ⇑w = e ∧ ⇑w.symm = e.symm ∧
      ∃ r, 0 < r ∧ w.target = Metric.ball 0 r := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (e.open_target.mem_nhds h.target)
    (e.symm.continuousAt h.target (show U ∈ 𝓝 (e.symm 0) by rwa [h.symm_zero])))
  let w := (e.symm.restr (Metric.ball 0 r)).symm
  have hw : w.source = e.source ∩ e ⁻¹' Metric.ball 0 r := by
    simp [w, Metric.isOpen_ball.interior_eq]
  have hsub : w.source ⊆ e.source ∩ U := by
    rw [hw]
    rintro y ⟨hy,hy'⟩
    exact ⟨hy, e.left_inv hy ▸ mem_preimage.mp (hs hy').2⟩
  refine ⟨w, ⟨?_, h.zero, h.prim.mono (hsub.trans inter_subset_left)⟩, hsub,
    rfl, rfl, r, hr, ?_⟩
  · simpa [hw, h.mem, h.zero]
  · simp only [w, OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.restr_source,
      OpenPartialHomeomorph.symm_source, Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right (hs.trans inter_subset_left)

lemma regular (h : Centered B c x e) (hx : x ∉ B.marks) : Primitive c e.source e := by
  simpa only [B.k_one hx, pow_one] using h.prim

lemma ne_zero (h : Centered B c x e) {y} (hy : y ∈ e.source) (hne : y ≠ x) : e y ≠ 0 :=
  fun he => hne (e.injOn hy h.mem (he.trans h.zero.symm))

lemma rotation (h : Centered B c x e) (hg : Centered B c x g) :
    ∃ ζ : ℂ, ζ ^ B.k x = 1 ∧ ∀ᶠ y in 𝓝 x, e y = ζ * g y := by
  obtain ⟨w,hw,hsub,-,-,r,hr,ht⟩ := h.disk hg.nhds
  have he := hsub.trans inter_subset_left
  have hgg := hsub.trans inter_subset_right
  have hpow := (h.prim.mono he).unique (hg.prim.mono hgg)
    (source_simply w hr ht).isPathConnected hw.mem (by simp [h.zero,hg.zero])
  have hp := source_path w hr ht (countable_singleton x)
  obtain ⟨a,ha⟩ := hp.nonempty
  let ζ := e a / g a
  have hk := B.k_pos x
  have hga : g a ≠ 0 := hg.ne_zero (hgg ha.1) ha.2
  have hζ : ζ ^ B.k x = 1 := by
    change (e a / g a) ^ _ = _
    have heq : e a ^ B.k x = g a ^ B.k x := hpow ha.1
    rw [div_pow,heq,div_self (pow_ne_zero _ hga)]
  have hu : ζ ≠ 0 := by rintro hh; simp [hh,hk.ne'] at hζ
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [hw.nhds] with y hy
  by_cases hy' : y = x
  · simp [hy', h.zero, hg.zero]
  exact eq_of_pow_eq (g := fun t => ζ * g t) hp.isConnected.isPreconnected hk
    (e.continuousOn.mono (inter_subset_left.trans he))
    (continuousOn_const.mul (g.continuousOn.mono (inter_subset_left.trans hgg)))
    (fun _ ht => mul_ne_zero hu (hg.ne_zero (hgg ht.1) ht.2))
    (fun t ht => by rw [mul_pow,hζ,one_mul]; exact hpow ht.1) ha
    (div_mul_cancel₀ _ hga).symm ⟨hy,hy'⟩

end Centered

namespace Profile

lemma regular_open (B : Profile) : IsOpen B.marksᶜ := B.finite.isClosed.isOpen_compl

lemma eventually_regular_or_eq (x : B.X) : ∀ᶠ y in 𝓝 x, y ∉ B.marks ∨ y = x := by
  have h : (B.marks \ {x}).Finite := B.finite.sdiff
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds (x := x) (by simp)]
    with y hy
  simpa only [mem_compl_iff,Set.mem_sdiff,mem_singleton_iff,not_and_or,not_not] using hy

end Profile

namespace Raw

variable (α : Raw B)
include α

lemma centered_disk (x : B.X) {U : Set B.X} (hu : U ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph B.X ℂ, Centered B α.c x e ∧ e.source ⊆ U ∧
      ∃ r, 0 < r ∧ e.target = Metric.ball 0 r := by
  obtain ⟨e,h⟩ := α.isForm x
  obtain ⟨w,hw,hsub,-,-,r,hr,ht⟩ := h.disk hu
  exact ⟨w,hw,hsub.trans inter_subset_right,r,hr,ht⟩

lemma regular_chart {x} (hx : x ∉ B.marks) :
    ∃ e : OpenPartialHomeomorph B.X ℂ, x ∈ e.source ∧ e.source ⊆ B.marksᶜ ∧
      Primitive α.c e.source e := by
  obtain ⟨e,h,hsub,-⟩ := α.centered_disk x (B.regular_open.mem_nhds hx)
  exact ⟨_, h.mem,hsub,h.regular hx⟩

lemma primitive_local (c : Cocycle B.X A) (x : B.X) :
    ∃ U ∈ 𝓝 x, ∃ f, Primitive c U f := by
  obtain ⟨e,h,-,r,hr,ht⟩ := α.centered_disk x univ_mem
  exact ⟨_, h.nhds, c.primitive_of_simply (source_simply e hr ht)⟩

lemma regular_dense : Dense (B.marksᶜ) := by
  intro x
  refine mem_closure_iff_nhds.mpr fun s hs => ?_
  obtain ⟨e,-,hsub,r,hr,ht⟩ := α.centered_disk x hs
  exact (source_path e hr ht B.finite.countable).nonempty.mono
    (inter_subset_inter_left _ hsub)

lemma regular_connected : IsConnected B.marksᶜ := by
  let inc : C(↥(B.marksᶜ), B.X) := ⟨_, continuous_subtype_val⟩
  have hd : DenseRange inc := by
    change Dense (range Subtype.val)
    rw [Subtype.range_val]
    exact α.regular_dense
  have hi := Curves.paths_surjective_locus inc hd (by
    intro x
    obtain ⟨e,h,-,r,hr,ht⟩ := α.centered_disk x univ_mem
    refine ⟨_, h.nhds, source_simply e hr ht, ?_⟩
    change IsPathConnected (Subtype.val ⁻¹' _)
    rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_val]
    rw [inter_comm]
    exact source_path e hr ht B.finite.countable)
  exact isConnected_iff_connectedSpace.mpr ((Curves.connected_iff_paths inc hd hi).mpr inferInstance)

lemma continuous_dev {x y} (p : Path x y) : Continuous (α.dev p) := by
  have sm : ∀ z, (Cocycle.pathEquiv α.c).SmallAt z := by
    intro z V hV
    obtain ⟨e,h⟩ := α.isForm z
    let f := fun y => e y ^ B.k z
    have hc : Tendsto (fun y => f y - f z) (𝓝 z) (𝓝 0) := by
      rw [← sub_self (f z)]
      exact (((e.continuousAt h.mem).pow _).sub continuousAt_const).tendsto
    refine ⟨_,inter_mem h.nhds (hc hV), ?_⟩
    intro y q hq
    rw [Cocycle.pathEquiv_eval, h.prim q (hq.trans inter_subset_left)]
    exact (hq q.target_mem_range).2
  exact (Cocycle.pathEquiv α.c).pathCont sm p

lemma primitive_continuousAt {x} {U : Set B.X} {f}
    (h : Primitive α.c U f) (hu : U ∈ 𝓝 x) : ContinuousAt f x := by
  obtain ⟨e,hx⟩ := α.isForm x
  refine (((e.continuousAt hx.mem).pow (B.k x)).add
    (continuousAt_const (y := f x))).congr ?_
  exact (hx.prim.add_const _).eventually_eq h hx.nhds hu
    (by simp [hx.zero,zero_pow (B.k_pos x).ne'])

lemma nonzero_loop (x) : ∃ p : πpath x x, α.c.ev p ≠ 0 := by
  by_contra! hh
  obtain ⟨f,hf,-⟩ := α.c.cob_of_loop hh
  have h : Primitive α.c univ f := hf ▸ Primitive.cob _ _
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    fun _ => α.primitive_continuousAt h univ_mem
  obtain ⟨y,-,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (Complex.continuous_re.comp hc).continuousOn
  obtain ⟨e,he,-,r,hr,ht⟩ := α.centered_disk y univ_mem
  have hs := (he.prim.add_const (f y)).unique (h.mono (subset_univ _))
    (source_simply e hr ht).isPathConnected he.mem
    (by simp [he.zero,zero_pow (B.k_pos y).ne'])
  obtain ⟨s,sp,sr⟩ := exists_between hr
  have hst : (s : ℂ) ∈ e.target := by simpa [ht,abs_of_pos sp] using sr
  have hval : f (e.symm s) = ↑(s ^ B.k y : ℝ) + f y := by
    simpa [e.right_inv hst] using (hs (e.map_target hst)).symm
  have : (f (e.symm s)).re ≤ (f y).re := hy (mem_univ _)
  rw [hval,Complex.add_re,Complex.ofReal_re] at this
  exact (lt_add_of_pos_left _ (pow_pos sp _)).not_ge this

end Raw

end OAI.NumberTheory.Transcendence.Arcs.Surface
