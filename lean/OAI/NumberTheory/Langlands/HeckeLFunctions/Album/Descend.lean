module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Theme

/-!
# Descent of the top filtration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open LinearAlgebra.Langlands


open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}

def cures (A : Album k G H) (P) : Submodule ℂ (Complexif (H.Labels G.Pt P)) :=
  Trial.complexSub (A.leaf P).domain

lemma Powers.cures_eq (p : A.Powers d₀) (P) :
    A.cures P = H.balancedC P d₀ :=
  congrArg Trial.complexSub (p.domain_eq P)

def cure (A : Album k G H) (P) :
    (A.trial P).complex.Solve (A.cures P) :=
  (A.ready P).solve.complex

lemma cure_rename (A : Album k G H) (f : P ⟶ Q) {x} (hx : x ∈ A.cures Q) :
    renameC G H f x ∈ A.cures P :=
  ⟨A.domain f hx.1,A.domain f hx.2⟩

lemma midC_cure [G.DivPull] [HaveOmega k] {X : (A.D P).Test} {Y : (A.D Q).Test}
    (i : A.Hop X Y) (x) :
    A.midC.map i ((A.cure Q).y Y x) =
      (A.cure P).y X ⟨_,A.cure_rename i.f x.prop⟩ :=
  Complexif.ext (mid_solve i _) (mid_solve i _)

lemma Plays.note (p : A.Plays d₀ d) (P N) :
    (H.palette G.Pt P N).Input (A.trial P).complex (A.D P).J
      (A.cures P) (H.toR N P.n) := by
  rw [p.cures_eq]
  exact (p.prepared P).input N

namespace Dance

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (N : Cutoff) (E : Twist Γ)


lemma leg_bijective (g) :
    Function.Bijective (fun i => ((r.sub g).label i).leg) := by
  let a g := fun i => ((r.sub g).label i).leg
  have m (g h) (e : h*g = 1) (i) : a g (a h i) = i := by
    change ((r.sub g ≫ r.sub h).label i).leg = i
    rw [← r.sub_mul,e,r.sub_one]; rfl
  exact ⟨Function.LeftInverse.injective (g := a g⁻¹) (m g⁻¹ g (mul_inv_cancel g)),
    fun i => ⟨a g⁻¹ i,m _ _ (inv_mul_cancel g) _⟩⟩

lemma presentation (p : H.Presented) :
    ∃ t : Arena.Presentation (H.toR N P.n), t.Graded ∧
      ∀ g, t.Comm (H.pullB le_rfl (r.sub g)) (H.pullR (r.sub g)) :=
  let ⟨t,h,e⟩ := p N P.n
  ⟨t,h,fun g => e _ (r.leg_bijective g)⟩

lemma present_split (p : H.Presented) (i) :
    ∃ f : r.Out E i →L[ℂ] r.Bg N E i, ∀ x, r.present N E i (f x) = x := by
  obtain ⟨t,h,e⟩ := r.presentation N p
  have j : r.model.Along (r.base N) id t.sectionL :=
    ⟨h.pres,fun g x => ((e g).on_section x).symm⟩
  refine ⟨Round.samePiece E j i,fun x => Subtype.ext (leftSlice_ext fun l => ?_)⟩
  rw [r.present_slice]
  erw [Round.samePiece_slice E j i x,t.split]

lemma quotient (p : H.Presented) (i) : Topology.IsQuotientMap (r.present N E i) :=
  let ⟨f,h⟩ := r.present_split N E p i
  quotient_of_section (r.present N E i).continuous f.continuous h

variable [G.DivPull] [HaveOmega k] (p : A.Plays d₀ d)

lemma bg_zero (i x) (hx : r.present N E i x = 0) :
    r.bgClass N E (p.whole P) i x = 0 := by
  obtain ⟨t,_,e⟩ := r.presentation N p.presented
  let z (X) : (r.W N E).obj X :=
    ((p.note P N).cadence t (A.cure P) (r.up X)).comp
      (TwistBy.twistEquiv E _ x.val)
  refine (r.voice_bg N E _ i x).null (fun X => -z X) ?_ ?_
  · intro X Y v
    rw [map_neg]
    refine congrArg _ (LinearMap.ext fun l => ?_)
    let j := r.hop v
    let g := r.deck.tag v
    refine ((p.note P N).natural_cadence t (A.cure P) (fiber N j) (e g)
      (fun w => ⟨_,(midC_cure j w).symm⟩) (leftSlice (l.comp (E.act g)) x.val)).trans ?_
    exact congrArg _ ((r.base N).pull_slice E x g l)
  · intro X
    rw [map_neg]
    refine LinearMap.ext fun l => ?_
    have q : H.toR N P.n (leftSlice l x.val) = 0 := by
      rw [← r.present_slice,hx]
      exact map_zero _
    have d := (p.note P N).d_cadence t (A.cure P) (r.up X) (leftSlice l x.val)
    erw [q,map_zero,sub_zero,map_neg] at d
    exact neg_eq_iff_eq_neg.mpr d

lemma swing_exists (i) :
    ∃ f : r.Out E i →ₗ[ℂ] r.Total N E,
      ∀ x, f (r.present N E i x) = r.bgClass N E (p.whole P) i x := by
  obtain ⟨f,h⟩ := r.present_split N E p.presented i
  refine ⟨(r.bgClass N E (p.whole P) i).comp f.toLinearMap, fun x => sub_eq_zero.mp ?_⟩
  change r.bgClass N E (p.whole P) i (f _) - _ = _
  rw [← map_sub]
  exact r.bg_zero N E p _ _ (by rw [map_sub,h,sub_self])

/-- Realization of the invariant model. -/
def swing (i) := (r.swing_exists N E p i).choose

lemma swing_present (i x) :
    r.swing N E p i (r.present N E i x) = r.bgClass N E (p.whole P) i x :=
  (r.swing_exists N E p i).choose_spec x

lemma hear_swing (i x l) :
    r.hear N E l (r.swing N E p i x) = p.play P N (leftSlice l x.val) := by
  obtain ⟨x,rfl⟩ := (r.quotient N E p.presented i).surjective x
  rw [swing_present,hear_bg,present_slice]
  exact ((p.prepared P).input N).image_p _ |>.symm

lemma swing_top (i x) : r.swing N E p i x ∈ r.top N E i :=
  let ⟨y,hy⟩ := (r.quotient N E p.presented i).surjective x
  (r.top_bg N E (p.whole P) ..).mpr ⟨y,by rw [← r.swing_present N E p,hy]⟩

lemma top_iff (i x) :
    x ∈ r.top N E i ↔ ∃ y, r.swing N E p i y = x :=
  ⟨fun hx =>
    let ⟨z,hz⟩ := (r.top_bg N E (p.whole P) ..).mp hx
    ⟨_,(r.swing_present N E p i z).trans hz⟩,
   by rintro ⟨_,rfl⟩; exact r.swing_top ..⟩

lemma transport_swing {F : Twist Δ} {u : F →L[ℂ] E} {b : r.Step s} (h : b.Allow u)
    (i x) :
    (A.band N).transport h (s.swing N F p i x) =
      r.swing N E p i (Step.out h i x) := by
  obtain ⟨x,rfl⟩ := (s.quotient N F p.presented i).surjective x
  rw [swing_present,← Step.present_bg,swing_present]
  exact transport_bg ..

variable [SplitResult]

lemma swing_injective (i) : Function.Injective (r.swing N E p i) := by
  intro x y e
  refine Subtype.ext (leftSlice_ext fun l => ((p.recital P).realizes N).injective ?_)
  change p.play P N _ = _
  erw [← r.hear_swing, ← r.hear_swing,e]

/-- Realization, topological and cohomological, of top on the quotient.
The invariant model itself is used for the top image with its topology. As on
powers this uses the identification of last-term sections given by
`(r.key N).settled E i (p.whole P)` (see `Chart.Settled.injective_cls`, `onto`).
`bgClass` is exactly the corresponding map into hypercohomology. -/
structure Shows : Prop where
  quotient (i) : Topology.IsQuotientMap (r.present N E i)
  rep (i x) : r.swing N E p i (r.present N E i x) = r.bgClass N E (p.whole P) i x
  top (i x) : x ∈ r.top N E i ↔ ∃ y, r.swing N E p i y = x
  injective (i) : Function.Injective (r.swing N E p i)
  /-- Crucially: identification exactly by pullback to the power. -/
  restriction (i x l) :
    r.hear N E l (r.swing N E p i x) = p.play P N (leftSlice l x.val)

theorem shows : r.Shows N E p where
  quotient := r.quotient N E p.presented
  rep := r.swing_present N E p
  top := r.top_iff N E p
  injective := r.swing_injective N E p
  restriction := r.hear_swing N E p

end Dance
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
