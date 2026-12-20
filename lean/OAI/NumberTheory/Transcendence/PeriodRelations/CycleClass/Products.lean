module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Components
public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest

/-!
# Geometry of products and diagonals
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

open SFT

variable {k : Type}

section Base

variable [CommRing k] {X Y Z : SchFT k}

lemma pair_isIso (f : Z ⟶ X) (g : Z ⟶ Y) (sq : IsPullback f.hom g.hom X.π Y.π) :
    IsIso (pair f g) := by
  have : IsIso (pair f g).hom := by
    rw [show (pair f g).hom = (sq.isoIsPullback _ _ (prod_pb X Y)).hom by
      apply (prod_pb X Y).hom_ext <;> simp]
    infer_instance
  exact SFT.isIso_of_hom _

lemma SP.prod (hx : SP X) (hy : SP Y) : SP (X.prod Y) := by
  have := MorphismProperty.of_isPullback (prod_pb X Y) hx.1
  have := MorphismProperty.of_isPullback (prod_pb X Y) hx.2
  exact hy.over (snd X Y)

lemma SQP.prod (hx : SQP X) (hy : SQP Y) : SQP (X.prod Y) := by
  have := MorphismProperty.of_isPullback (prod_pb X Y) hx.1
  have := MorphismProperty.of_isPullback (prod_pb X Y) hx.2
  exact hy.over (snd X Y)

lemma SP.of_prod (hx : SP X) (hy : SP Y) (f : Z ⟶ X) (g : Z ⟶ Y)
    (sq : IsPullback f.hom g.hom X.π Y.π) : SP Z := by
  have := pair_isIso f g sq
  exact (hx.prod hy).over (pair f g)

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma dim_prod {d e} (hd : SmoothOfRelativeDimension d X.π)
    (he : SmoothOfRelativeDimension e Y.π) :
    SmoothOfRelativeDimension (d+e) (X.prod Y).π := by
  have := MorphismProperty.of_isPullback (prod_pb X Y) hd
  rw [← (snd X Y).over]; infer_instance

lemma open_compl [IsNoetherianRing k] (h : SQP X) (s : Set X.X) (hs : IsClosed s) :
    ∃ (U : SchFT k) (j : U ⟶ X), SQP U ∧ IsOpenImmersion j.hom ∧ Set.range j.hom = sᶜ := by
  let V : X.X.Opens := ⟨_,hs.isOpen_compl⟩
  refine ⟨_, X.openImm V, h.of_open (X.openImm V), inferInstance, ?_⟩
  rw [openImm_hom, Scheme.Opens.range_ι]; rfl

/-! ## Sections and diagonals -/

/-- Section type. -/
abbrev Sect (X : SchFT k) := base (Sp k) ⟶ X

lemma sect_closed (s : Sect X) : IsClosedImmersion s.hom :=
  isClosedImmersion_of_comp s X.toBase (by
    rw [show s ≫ X.toBase = 𝟙 _ from Subsingleton.elim .., id_hom]
    infer_instance)

abbrev dbl (X : SchFT k) := pair (𝟙 X) (𝟙 X)

lemma dbl_closed (X : SchFT k) : IsClosedImmersion (dbl X).hom :=
  isClosedImmersion_pair_left _ _

abbrev slice (X : SchFT k) (s : Sect Y) := pair (𝟙 X) (X.toBase ≫ s)

lemma slice_closed (X : SchFT k) (s : Sect Y) : IsClosedImmersion (slice X s).hom :=
  isClosedImmersion_pair_left _ _

lemma dbl_square (i : X ⟶ Y) (j : X ⟶ Z) (f g : Y ⟶ Z)
    (hf : i ≫ f = j) (hg : i ≫ g = j)
    [Mono i.hom]
    (lift : ∀ {T : SchFT k} (a : T ⟶ Y), a ≫ f = a ≫ g → ∃ b, b ≫ i = a) :
    IsPullback i.hom j.hom (pair f g).hom (dbl Z).hom := by
  have := mono_of_hom i
  apply isPullback_hom
  refine .mk' (by simp [dbl, comp_pair, hf, hg]) (fun _ _ _ h _ => (cancel_mono i).mp h) ?_
  intro T a c e
  have ef : a ≫ f = c := by simpa [dbl] using e =≫ fst _ _
  have eg : a ≫ g = c := by simpa [dbl] using e =≫ snd _ _
  obtain ⟨b,hb⟩ := lift a (ef.trans eg.symm)
  exact ⟨b,hb,by rw [← hf, ← Category.assoc, hb, ef]⟩

lemma slice_square (s : Sect X) :
    IsPullback s.hom s.hom (slice X s).hom (dbl X).hom := by
  have := sect_closed s
  refine dbl_square _ _ _ _ (by simp) ?_ ?_
  · rw [← Category.assoc, show s ≫ X.toBase = 𝟙 _ from Subsingleton.elim .., Category.id_comp]
  · exact fun a h => ⟨a ≫ X.toBase, by rw [Category.assoc, ← h, Category.comp_id]⟩

lemma slice_fiber (X : SchFT k) (s : Sect Y) :
    IsPullback (slice X s).hom X.toBase.hom (snd X Y).hom s.hom := by
  refine .of_right ?_ ?_ (prod_pb X Y)
  · simp [slice]
    exact .of_horiz_isIso ⟨by simp⟩
  · simp [slice]

/-- Preimage of diagonal under product, given pullback data. -/
lemma dbl_prod {W : SchFT k} (i : W ⟶ X) (j : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (sq : IsPullback i j f g) :
    IsPullback (pair i j).hom (i ≫ f).hom (prodMap f g).hom (dbl Z).hom := by
  have : Mono (pair i j) := by
    exact ⟨fun a b h => sq.hom_ext (by simpa using h =≫ fst X Y) (by simpa using h =≫ snd X Y)⟩
  refine dbl_square _ _ _ _ (by simp) (by simp [sq.w]) ?_
  intro T a e
  obtain ⟨b,h,k⟩ := sq.exists_lift (a ≫ fst _ _) (a ≫ snd _ _) (by simpa)
  exact ⟨b, prod_ext (by simpa) (by simpa)⟩

end Base

variable [Field k] {X Y : SchFT k}

/-- Unique point of the base. -/
def basePt (k : Type) [Field k] : (base (Sp k)).X := (default : Sp k)

lemma basePt_gen (k : Type) [Field k] : GenPt (basePt k) := by
  change IsGenericPoint (basePt k : Sp k) Set.univ
  rw [show (basePt k : Sp k) = genericPoint _ from Subsingleton.elim ..]
  exact genericPoint_spec _

lemma base_pc (k : Type) [Field k] : PC (base (Sp k)) 0 :=
  ⟨⟨inferInstanceAs (Smooth (𝟙 (Sp k))), inferInstanceAs (IsProjective (𝟙 (Sp k)))⟩,
    inferInstanceAs (ConnectedSpace (Sp k)),
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Sp k)))⟩

variable [IsAlgClosed k]

lemma exists_sect {x : X.X} (h : ClosedPt x) : ∃ s : Sect X, s.hom (basePt k) = x := by
  obtain ⟨y,rfl⟩ := SFT.exists_ratPt h
  refine ⟨X.sectionEquiv y, ?_⟩
  unfold Scheme.pt.support
  exact congrArg y.val.hom (Subsingleton.elim (basePt k : Sp k) _)

lemma PC.sect {d} (p : PC X d) : Nonempty (Sect X) := by
  obtain ⟨x,hx⟩ := p.closed
  obtain ⟨s,-⟩ := exists_sect hx
  exact ⟨s⟩

lemma PC.prod {d e} (p : PC X d) (q : PC Y e) : PC (X.prod Y) (d+e) := by
  refine ⟨p.sp.prod q.sp, ?_, dim_prod p.dim q.dim⟩
  have := q.conn
  have := MorphismProperty.of_isPullback (prod_pb X Y)
    (X.π.geometricallyConnected_iff_of_algClosed.mpr p.conn)
  have := MorphismProperty.of_isPullback (prod_pb X Y) p.sp.1
  exact GeometricallyConnected.connectedSpace (snd X Y).hom (snd X Y).hom.isOpenMap

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
