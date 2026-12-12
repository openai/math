module

import Mathlib.Algebra.AlgebraicCard

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Sections
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch

/-!
# The étale higher direct image travels correctly

Over a smooth affine algebraic curve over an algebraic extension of ℚ,
for solid single cells. Combine edge isomorphisms and propagation.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Cell Arch Function Curves

variable {S T : Scheme.{0}}

local notation "idC" => Sp.pt (RingHom.id ℂ)

section Obs
variable {X : Cell (SFT S)} {x : S.pt ℂ}

abbrev observe (L : X.Leg (toGeomPt x)) (m : ℕ) (i : ℤ) :
    L.cell.Het (ZMod m) i → X.HB x (ZMod m) i :=
  X.relEB (ZMod m) i x ∘ L.stalk (ZMod m) i

lemma observe_pull [ZigComparison] (L : X.Leg (toGeomPt x)) (m : ℕ) (i : ℤ) (v) :
    L.arrow.pullB (ZMod m) i (pt_idC x) (observe L m i v) = L.cell.EB idC (ZMod m) i v :=
  L.cart.relEB_stalk v

lemma bijective_observe [ArtinKit] (L : X.Leg (toGeomPt x)) (m : ℕ) [NeZero m] (i : ℤ) :
    Bijective (observe L m i) := by
  refine ((L.cart.bijective_pullB (ZMod m) i (pt_idC x)).of_comp_iff' _).mp ?_
  exact (congrArg Bijective (funext (observe_pull L m i))).mpr (ArtinKit.EB ..)

end Obs

section

variable {X : SFT S} {Y : SFT T} {f : T ⟶ S}

open Along

lemma cart_comp_base {V : Scheme} {Z : SFT V} {g : V ⟶ T}
    (d : SFT.Cart g Z Y) (c : SFT.Cart f Y X)
    {w} (k : SFT.Cart w Z X) (e : g ≫ f = w) (h : d.hom ≫ c.hom = k.hom) :
    (singleCart d).base ≫ (singleCart c).base = (singleCart k).base := by
  rw [← comp'_base _ _ _ e]
  simp only [singleCart, single_comp', h]

end

variable {X : SFT S}

abbrev leg (X : SFT S) (x : S.pt ℂ) : (single X).Leg (toGeomPt x) :=
  ⟨_,_,Along.isCart_singleCart (X.cart x.hom)⟩

abbrev look (X : SFT S) (m i) (x : S.pt ℂ) :=
  observe (leg X x) m i ∘ edgeCell X m i x

attribute [local irreducible] CxSh.god CxSh.sectionCx Geom.pushCx Along.pullHet

variable {m : ℕ} {i : ℤ}

lemma reading [ZigComparison] {U : S.EtChart} {s : Fam X m i U} (hs : Spread s) :
    ∃ (Y : SFT U.left) (c : SFT.Cart U.hom Y X) (a : (single Y).Het (ZMod m) i),
      ∀ (x : S.pt ℂ) (t : (toGeomPt x).Lift U.hom),
      let y : U.left.pt ℂ := ⟨t.hom⟩
      ∀ h : U.hom.pt y = x,
        (Along.singleCart c).pullB (ZMod m) i h (look X m i x (s _ t)) =
          (single Y).EB y (ZMod m) i a := by
  obtain ⟨Y,c,a,ha⟩ := hs
  obtain ⟨a,rfl⟩ := (one m i Y).surjective a
  refine ⟨Y,c,a,?_⟩
  intro x t y h
  obtain ⟨d,e⟩ := lift_cart c t.fac (X.cart x.hom)
  have eq : edgeCell X m i x (s _ t) = (Along.singleCart d).pullHet (ZMod m) i a := by
    apply (one ..).injective
    rw [one_edgeCell, one_pull]
    exact (ha x t d e).symm
  unfold look observe
  have hc := Along.isCart_singleCart c
  rw [comp_apply, comp_apply, eq,
    (leg X x).stalk_pull _ _ hc t (Along.singleCart d) (cart_comp_base d c _ t.fac e) a]
  exact hc.relEB_germ t (pt_idC y) h a

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {P : Type} [TopologicalSpace P]

lemma stationary [PreconnectedSpace P] {b : P → (Sp K).pt ℂ}
    (hb : Continuous b) (t u : P) : b t = b u := by
  apply LeftInverse.injective Sp.pt_toRingHom
  ext x
  have finite : (Set.range (fun t => (b t).toRingHom x)).Finite := by
    apply ((minpoly ℚ x).rootSet_finite ℂ).subset
    rintro _ ⟨t,rfl⟩
    refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)).mpr ?_
    exact minpoly.aeval_algHom ℚ
      (⟨(b t).toRingHom,by intro; simp⟩ : K →ₐ[ℚ] ℂ) x
  exact (isPreconnected_range (Sp.continuous_toRingHom hb x)).isDiscrete_iff_subsingleton.mp
    finite.isDiscrete (Set.mem_range_self _) (Set.mem_range_self _)

variable (f : S ⟶ Sp K) [Smooth f]

open scoped unitInterval

include f in
lemma read_path [ZigComparison]
    (solid : (single X).Stiff (SFT.anOver S) (.id _))
    {U : S.EtChart} [IsAffine U.left] {s : Fam X m i U} (hs : Spread s)
    (e : C(P, S.pt ℂ)) (l : ∀ t, (toGeomPt (e t)).Lift U.hom)
    (hl : Continuous (fun t => (⟨(l t).hom⟩ : U.left.pt ℂ)))
    (x y) (p : πpath x y) :
    solid.tr (ZMod m) i (p.map e) (look X m i _ (s _ (l x))) =
      look X m i _ (s _ (l y)) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  obtain ⟨p,rfl,rfl⟩ := p
  obtain ⟨Y,c,a,h⟩ := reading hs
  let d : C(I,U.left.pt ℂ) := ⟨_,hl.comp p.continuous⟩
  have hd (t) : U.hom.pt (d t) = (e.comp p) t := Scheme.pt.ext (l (p t)).fac
  have : IsSFT (U.hom ≫ f) := {}
  obtain ⟨b,hb⟩ := exists_probe_EB (U.hom ≫ f) d _ (fun t =>
    stationary ((U.hom ≫ f).continuous_pt.comp d.continuous) t 0) a
  have hc := Along.isCart_singleCart c
  obtain ⟨b,rfl⟩ := (hc.bijective_probePull (ZMod m) i hd).surjective b
  have eq (t) : look X m i _ (s _ (l (p t))) =
      (single X).evB (ZMod m) i (e.comp p) t rfl b := by
    apply (hc.bijective_pullB (ZMod m) i (hd t)).injective
    exact (h _ _ (hd t)).trans ((hb t).symm.trans
      ((Along.singleCart c).evB_probePull (ZMod m) i hd t rfl rfl (hd t) b))
  refine (congrArg (solid.tr (ZMod m) i (.mk ⟨e.comp p,rfl,rfl⟩)) (eq 0)).trans
    (Eq.trans ?_ (eq 1).symm)
  exact solid.tr_ev (ZMod m) i ⟨e.comp p,rfl,rfl⟩ (e.comp p) (.id _)
    (fun _ => rfl) rfl rfl _

lemma embeddable : Nonempty (K →+* ℂ) :=
  ⟨(IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom⟩

lemma countable : Countable K :=
  Set.countable_univ_iff.mp ((Algebraic.countable ℚ K).mono
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))

include f in
lemma follows [ArtinKit] [NeZero m]
    (solid : (single X).Stiff (SFT.anOver S) (.id _))
    (h : ∀ x, Bijective (edge X m i x)) :
    ∃ l : (sheaf X m i).Lisse, ∀ x y (p : πpath x y) v,
      look X m i y ((Arch.path (.id _) p).tr l v) =
        solid.tr (ZMod m) i p (look X m i x v) := by
  let e x := Equiv.ofBijective (look X m i x)
    ((bijective_observe (leg X x) m i).comp (edgeCell_of (h x)))
  let tr {x y} (p : πpath x y) :=
    (e x).trans ((solid.tr (ZMod m) i p).toEquiv.trans (e y).symm)
  have eq x y (p : πpath x y) v :
      e y (tr p v) = solid.tr (ZMod m) i p (e x v) :=
    (e y).apply_symm_apply _
  have := countable (K := K)
  have := embeddable (K := K)
  have track : Tracks tr (sheaf X m i) := by
    refine ⟨?_,?_,?_⟩
    · intro x y z p q
      refine Equiv.ext fun v => (e z).injective ?_
      rw [Equiv.trans_apply (tr p) (tr q), eq, eq, eq]
      exact Stiff.tr_trans_apply ..
    · intro x
      have : Finite ((single X).HB x (ZMod m) i) := Module.finite_of_finite (ZMod m)
      exact Finite.of_injective _ (e x).injective
    · intro x v
      obtain ⟨U,_,t,s,hs,sp,hv⟩ := through f x v
      refine ⟨U,t,s,hs,?_,hv⟩
      intro P _ g l hl a b p
      exact (e _).injective ((eq ..).trans (read_path f solid sp g l hl a b p))
  refine ⟨track.lisse f, fun x y p v => ?_⟩
  rw [track.walk f]
  exact eq ..

variable (K) {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.Smooth K A] [Ring.DimensionLEOne A]

include K

lemma returns [ArtinKit] [ArtinProper.{1}] [EtLocalBC.{0}]
    [TopSite.LocalSlice.{0,0}] [Betti.AnRegular]
    (Y : SchFT A) (solid : Solid (single Y)) :
    Returns Y := by
  have := countable (K := K)
  have : Smooth (Sp.map (algebraMap K A)) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  exact {
    edge_iso := edge_curve K Y solid
    edge_nat := fun _ _ _ _ => edge_nat _ _ _
    lisse := fun _ _ _ => (follows (Sp.map (algebraMap K A)) solid
      (edge_curve K Y solid _ _)).choose
  }

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
