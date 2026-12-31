module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Legend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Intrinsic covering and motion over a dense presentation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k l l' : Type} [CommRing k] [CommRing l] [CommRing l']
  {D : Display k} {E : Display l} {E' : Display l'}
  {G G' : Type} [Group G] [Group G'] {S : Deck E G} {S' : Deck E' G'}
  {e : Retag k l} {e' : Retag k l'}

namespace Deck

/-- Identification of canonical discrete deck torsors over a common presentation.
When these are universal there's always such an identification, unique up
to a unique translation (conjugating the motion). -/
structure Alignment (F : View e D S.quot) (F' : View e' D S'.quot) where
  motion : G ≃* G'
  dial (X : D.Test) : X.base.space → G'
  lc (X) : IsLocallyConstant (dial X)
  natural {X Y} (f : X ⟶ Y) (x) :
    dial X x * motion ((S.tag (F.map f))⁻¹) =
      (S'.tag (F'.map f))⁻¹ * dial Y (locMap f x)


variable {F : View e D S.quot} {F' : View e' D S'.quot}

def Alignment.toMap [TopologicalSpace G] [TopologicalSpace G']
    [DiscreteTopology G] (A : Alignment F F') :
    TransLaw.Map (S.canonical.view F) (S'.canonical.view F') where
  phi := ⟨A.motion.toMonoidHom, continuous_of_discreteTopology⟩
  val X := ⟨A.dial X,(A.lc X).continuous⟩
  natural := A.natural

section
variable [IsSite D] [IsSite E] [IsSite E']

theorem hasAlignment (F : View e D S.quot) (F' : View e' D S'.quot)
    [IsDenseView F] [IsDenseView F']
    (U : S.UniversalDiscrete) (U' : S'.UniversalDiscrete) :
    Nonempty (Alignment F F') := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace G' := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology G' := ⟨rfl⟩
  have a := Universal.view (T := S.canonical) U F
  have b := Universal.view (T := S'.canonical) U' F'
  obtain ⟨p⟩ := a.hasMap (T := S'.canonical.view F')
  obtain ⟨q,h,h'⟩ := a.inverse b p
  exact ⟨⟨{
    toFun := p.phi
    invFun := q.phi
    left_inv x := congrArg (fun t => t.phi x) h
    right_inv x := congrArg (fun t => t.phi x) h'
    map_mul' := map_mul p.phi
  }, fun X => p.val X, fun X => (IsLocallyConstant.iff_continuous _).mpr (p.val X).continuous,
    p.natural⟩⟩


omit [IsSite E'] in
theorem alignment_unique [IsDenseView F] (U : S.UniversalDiscrete)
    (A B : Alignment F F') :
    ∃! c : G', (∀ g, B.motion g = c⁻¹ * A.motion g * c) ∧
        ∀ X x, B.dial X x = A.dial X x * c := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace G' := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology G' := ⟨rfl⟩
  have a := Universal.view (T := S.canonical) U F
  obtain ⟨X,⟨x⟩⟩ := a.hasTest
  obtain ⟨c,h,_⟩ := a.translate A.toMap B.toMap
  have d (Y y) : B.dial Y y = A.dial Y y * c := congrArg (fun t => t.val Y y) h.symm
  exact ⟨c, ⟨fun g => congrArg (fun t => t.phi g) h.symm,d⟩, fun _ s =>
    mul_left_cancel ((s.2 X x).symm.trans (d X x))⟩

end

end Deck

theorem locally_const [IsSite D] {X : D.Test} {M : Type}
    {a : X.base.space → M} (h : IsLocallyConstant a) :
    Locally X fun _ f => ∃ m, ∀ x, a (locMap f x) = m := by
  have ex (x : X.base.space) : ∃ b : X.base.unop, x ∈ PrimeSpectrum.basicOpen b ∧
      ∀ y ∈ PrimeSpectrum.basicOpen b, a y = a x := by
    obtain ⟨U,o,X,e⟩ := (IsLocallyConstant.iff_exists_open _).mp h x

    obtain ⟨_,⟨b,rfl⟩,hb,s⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
      |>.exists_subset_of_mem_open X o
    exact ⟨b,hb, fun _ hy => e _ (s hy)⟩
  choose b hb eq using ex
  let U : X.base.space → Set X.base.space := fun x => (PrimeSpectrum.basicOpen (b x)).carrier
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    U (fun _ => (PrimeSpectrum.basicOpen _).isOpen)
    (by intro x _; rw [Set.mem_iUnion]; exact ⟨x,hb x⟩)
  have basic : AffBasic (fun x : t => (toAway _ (b x)).op) := by
    refine Or.inl ⟨fun x => b x, ?_, fun _ => principal_toAway ..⟩
    by_contra h
    obtain ⟨I,max,le⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ (⟨I,max.isPrime⟩ : PrimeSpectrum _)))
    obtain ⟨xt,hxt⟩ := Set.mem_iUnion.mp hx
    exact hxt (le (Ideal.subset_span (Set.mem_range.mpr ⟨⟨x,xt⟩,rfl⟩)))
  refine (BasicCover.lift X basic).covering.locally (fun x Z f => ⟨a x.val,fun z => eq _ _ ?_⟩)
  rw [locMap_comp, ContinuousMap.comp_apply]
  unfold locMap
  erw [BasicCover.base_lift]
  exact fun h => (locMap f z).isPrime.ne_top ((locMap f z).asIdeal.eq_top_of_isUnit_mem h
    (toAway_unit ..))


namespace Deck.Alignment

variable {F : View e D S.quot} {F' : View e' D S'.quot} (A : Alignment F F')

/-- Simultaneous choices of lifts, on the nose, compatible with the alignment. -/
structure Label (X : D.Test) : Type 1 where
  src : G
  tgt : G'
  agree : ∀ x, A.dial X x * A.motion src = tgt

theorem eq {X} {a b : Label A X} (s : a.src = b.src) (t : a.tgt = b.tgt) :
    a = b := by cases a; cases b; cases s; cases t; rfl

def restrict {X Y} (f : X ⟶ Y) (g h)
    (ok : ∀ x, A.dial Y (locMap f x) * A.motion g = h) : Label A X where
  src := (S.tag (F.map f))⁻¹ * g
  tgt := (S'.tag (F'.map f))⁻¹ * h
  agree x := by rw [map_mul, ← mul_assoc, A.natural, mul_assoc, ok]

/-- Common presentation, strict constant deck labels on both sides. -/
def slates : Presentation D where
  val := Label A
  map f v := A.restrict f v.src v.tgt (fun _ => v.agree _)
  map_id a := A.eq (by simp [restrict]) (by simp [restrict])
  map_comp f g v := A.eq (by simp [restrict,mul_assoc]) (by simp [restrict,mul_assoc])
  rel _ := Eq
  equiv _ := eq_equivalence
  stable := by intros; subst_vars; rfl


variable [IsSite D]

omit [IsSite D] in
theorem detects {X : D.Test} {a b : Label A X}
    (e : a.src = b.src ∨ a.tgt = b.tgt) :
    Locally X fun _ f => A.slates.rel _ (A.slates.map f a) (A.slates.map f b) := by
  rcases isEmpty_or_nonempty X.base.space with hem|hx
  · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp hem
    exact Locally.of_empty
  obtain ⟨x⟩ := hx
  suffices a = b from Locally.all fun _ _ => congrArg _ this
  rcases e with e|e
  · exact A.eq e (by rw [← a.agree x, ← b.agree x, e])
  · exact A.eq (A.motion.injective (mul_left_cancel
      ((a.agree x).trans (e.trans (b.agree x).symm)))) e

/-- First leg. -/
def source : Legend A.slates F where
  lab := Label.src
  tag {_ _ f x y} h := by
    change x = A.slates.map f y at h
    rw [h]
    exact (mul_inv_cancel_left _ _).symm
  detects h := A.detects (.inl h)
  rich {X} g := by
    refine (locally_const (A.lc X)).mono ?_
    rintro Y f ⟨m,hm⟩
    exact ⟨A.restrict f g (m * A.motion g) (by simp [hm]), (mul_inv_cancel_left _ _).symm⟩


/-- Second leg. -/
def target : Legend A.slates F' where
  lab := Label.tgt
  tag {_ _ f x y} h := by
    change x = A.slates.map f y at h
    rw [h]
    exact (mul_inv_cancel_left _ _).symm
  detects h := A.detects (.inr h)
  rich {X} g := by
    refine (locally_const (A.lc X)).mono ?_
    rintro Y f ⟨m,hm⟩
    exact ⟨A.restrict f (A.motion.symm (m⁻¹ * g)) g (by simp [hm]),
      (mul_inv_cancel_left _ _).symm⟩

def sway (g : G) {X} (a : Label A X) : Label A X where
  src := a.src * g⁻¹
  tgt := a.tgt * (A.motion g)⁻¹
  agree x := by rw [map_mul, map_inv, ← mul_assoc, a.agree]

def turnLabel (g : G) : A.slates.Hom A.slates where
  app _ := A.sway g
  resp f x y h := by
    change x = A.slates.map f y at h
    rw [h]
    exact A.eq (mul_assoc ..) (mul_assoc ..)

theorem turn_source (g) : A.source.Turns (A.turnLabel g) g := fun _ => rfl

theorem turn_target (g) : A.target.Turns (A.turnLabel g) (A.motion g) := fun _ => rfl

end Deck.Alignment

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
