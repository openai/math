module

public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Pulling pairs -/

public section
open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X D U : SFT S} {Y E V : SFT T}
  {i : D ⟶ X} {j : U ⟶ X} {k : E ⟶ Y} {l : V ⟶ Y}

lemma range_cart_sq {P A B C : Scheme.{u}} {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ C} {d : B ⟶ C}
    (sq : IsPullback a b c d) : Set.range a = c ⁻¹' Set.range d := by
  simpa using Scheme.image_preimage_eq_of_isPullback sq.flip Set.univ

lemma TruePair.of_pullback (h : TruePair k l)
    {f : X.X ⟶ Y.X} {g : D.X ⟶ E.X} {p : U.X ⟶ V.X}
    (sq : IsPullback i.hom g f k.hom) (tq : IsPullback j.hom p f l.hom) :
    TruePair i j where
  closed := MorphismProperty.of_isPullback sq.flip h.closed
  openImm := MorphismProperty.of_isPullback tq.flip h.openImm
  range := by rw [range_cart_sq sq, range_cart_sq tq, h.range, Set.preimage_compl]

lemma TruePair.range_of_pullback (h : TruePair i j) (h' : TruePair k l)
    {f : X.X ⟶ Y.X} {g : D.X ⟶ E.X} (sq : IsPullback i.hom g f k.hom) :
    Set.range j.hom = f ⁻¹' Set.range l.hom := by
  rw [h.range, h'.range, range_cart_sq sq, Set.preimage_compl]

lemma TruePair.pullback_open (h : TruePair i j) (h' : TruePair k l)
    {f : X.X ⟶ Y.X} {g : D.X ⟶ E.X} (sq : IsPullback i.hom g f k.hom)
    {p : U.X ⟶ V.X} (comm : j.hom ≫ f = p ≫ l.hom) :
    IsPullback j.hom p f l.hom :=
  have := h.openImm
  have := h'.openImm
  (IsOpenImmersion.isPullback _ _ _ _ comm (SetLike.coe_injective
    (h.range_of_pullback h' sq).symm)).flip

variable {d : ℕ} {u : S ⟶ T} {a : Cart u X Y} {b : Cart u D E} {c : Cart u U V}

lemma TruePair.of_cart (h : TruePair k l) (hc : b.Comm a i k) (ho : c.Comm a j l) :
    TruePair i j :=
  h.of_pullback hc.pb.flip ho.pb.flip

lemma PDPair.of_cart (h : PDPair k l d) (hc : b.Comm a i k) (ho : c.Comm a j l) :
    PDPair i j d :=
  have := h.smooth
  { h.toTruePair.of_cart hc ho with
    proper := MorphismProperty.of_isPullback a.pb h.proper
    smooth := c.smooth_π
    dim := by intro; rw [c.rdim_π, h.dim] }

lemma ThomPair.of_cart (h : ThomPair k l d) (hc : b.Comm a i k) (ho : c.Comm a j l) :
    ThomPair i j d :=
  have := h.smooth
  have := h.smooth_closed
  { h.toTruePair.of_cart hc ho with
    smooth := a.smooth_π
    smooth_closed := b.smooth_π
    codim := by
      intro
      rw [a.rdim_π, ← Scheme.Hom.comp_apply, hc.eq, Scheme.Hom.comp_apply,
        h.codim, b.rdim_π] }

lemma Hom.exists_lift_closed [IsClosedImmersion i.hom] (f : U ⟶ X)
    (h : i.hom.ker ≤ f.hom.ker) :
    ∃ g : U ⟶ D, g ≫ i = f := by
  refine ⟨⟨IsClosedImmersion.lift _ _ h, ?_⟩, Hom.ext (IsClosedImmersion.lift_fac ..)⟩
  rw [← i.over, IsClosedImmersion.lift_fac_assoc, f.over]

lemma Hom.exists_lift_open [IsOpenImmersion j.hom] (f : D ⟶ X)
    (h : Set.range f.hom ⊆ Set.range j.hom) :
    ∃ g : D ⟶ U, g ≫ j = f := by
  refine ⟨⟨IsOpenImmersion.lift _ _ h, ?_⟩, Hom.ext (IsOpenImmersion.lift_fac ..)⟩
  rw [← j.over, IsOpenImmersion.lift_fac_assoc, f.over]

variable {X' D' U' : SFT S} {i' : D' ⟶ X'} {j' : U' ⟶ X'}

lemma TruePair.exists_lift_open (h : TruePair i j) (h' : TruePair i' j')
    {f : X ⟶ X'} {g : D ⟶ D'} (sq : IsPullback i g f i') :
    ∃ p : U ⟶ U', IsPullback j p f j' := by
  have := h'.openImm
  have s := isPullback_hom sq
  have e := h.range_of_pullback h' s
  obtain ⟨p, hp⟩ := (j ≫ f).exists_lift_open (j := j') (by
    rintro _ ⟨x, rfl⟩
    exact e.le (Set.mem_range_self x))
  exact ⟨p, isPullback_of_hom (h.pullback_open h' s (congrArg Hom.hom hp.symm))⟩

lemma ThomPair.of_smooth_aux (h : TruePair i j)
    [Smooth X'.π] [Smooth D'.π]
    (hd : ∀ x, X'.π.rdim (i'.hom x) = D'.π.rdim x + d)
    {f : X ⟶ X'} [Smooth f.hom] {g : D ⟶ D'} (sq : IsPullback i g f i') :
    ThomPair i j d :=
  have s := isPullback_hom sq
  have : Smooth g.hom := MorphismProperty.of_isPullback s inferInstance
  { h with
    smooth := f.smooth_π
    smooth_closed := g.smooth_π
    codim := by
      intro x
      rw [← f.over, ← g.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_comp,
          Scheme.Hom.rdim_baseChange s, ← Scheme.Hom.comp_apply, s.w,
          Scheme.Hom.comp_apply, hd, Nat.add_assoc] }

lemma ThomPair.pull_of_smooth (h' : ThomPair i' j' d) (h : TruePair i j)
    {f : X ⟶ X'} [Smooth f.hom] {g : D ⟶ D'} (sq : IsPullback i g f i') :
    ThomPair i j d :=
  have := h'.smooth
  have := h'.smooth_closed
  .of_smooth_aux h h'.codim sq

lemma ThomPair.of_pullback_smooth (h' : ThomPair i' j' d)
    {f : X ⟶ X'} [Smooth f.hom] {g : D ⟶ D'} (sq : IsPullback i g f i')
    {p : U ⟶ U'} (tq : IsPullback j p f j') :
    ThomPair i j d :=
  h'.pull_of_smooth (h'.toTruePair.of_pullback (isPullback_hom sq) (isPullback_hom tq)) sq

variable [IsLocallyNoetherian S] (W : X.X.Opens)

lemma TruePair.openSub (h : TruePair i j) :
    TruePair (i.openSub _ W le_rfl) (j.openSub _ W le_rfl) :=
  h.of_pullback (i.isPullback_openSub W) (j.isPullback_openSub W)

lemma ThomPair.openSub (h : ThomPair i j d) :
    ThomPair (i.openSub _ W le_rfl) (j.openSub _ W le_rfl) d :=
  h.pull_of_smooth (h.toTruePair.openSub W)
    (isPullback_of_hom (i.isPullback_openSub W))

lemma ThomPair.pull_off (h' : ThomPair i' j' d) {f : X ⟶ X'} [Smooth f.hom]
    {g : D ⟶ D'} (sq : IsPullback i g f i') :
    ThomPair i i.offImm d :=
  have := MorphismProperty.of_isPullback (isPullback_hom sq).flip h'.closed
  h'.pull_of_smooth i.truePair_offImm sq

end AlgebraicGeometry.SFT
