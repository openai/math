module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! # Open induction, stabilization and purity

For a predicate `P` on morphisms as in `SchFTInductionHyp`, the assertion
that `P` holds on an open immersion is local on the target (in a sense).

Also multiplication by a projective line preserves the class of predicates.
Finally, a tubular neighborhood argument shows how to verify `P` on
complements of divisors by comparison with a projective line. These combine
to enable proof of `SchFTInduction` by induction on dimension.

The final API here is `Removable`: open subsets whose inclusion after any
étale base change satisfies every induction predicate. These are closed
under finite intersections and may be recognized locally. See
`removable_chart` for the combined purity result.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

lemma isEmpty_initial_SFT (S : Scheme) : IsEmpty (⊥_ (SFT S)).X :=
  isInitial_iff_isEmpty.mp ⟨IsInitial.isInitialObj (SFT.forget S) _ initialIsInitial⟩

namespace SchFTInductionHyp

variable {K : Type} [Field K] {X Y Z : SchFT K}
  {P : MorphismProperty (SchFT K)} (hP : SchFTInductionHyp P)

/-- Objectwise predicate. -/
def Good (P : MorphismProperty (SchFT K)) (X : SchFT K) : Prop :=
  P (initial.to X)

include hP

lemma pre {f : X ⟶ Y} (g : Y ⟶ Z) (hf : P f) : P (f ≫ g) ↔ P g :=
  have := hP.twoThree
  P.precomp_iff (W' := P) _ _ hf

lemma post (f : X ⟶ Y) {g : Y ⟶ Z} (hg : P g) : P (f ≫ g) ↔ P f :=
  have := hP.twoThree
  P.postcomp_iff (W' := P) _ _ hg

lemma iso (f : X ⟶ Y) [IsIso f] : P f :=
  hP.isom _ inferInstance

lemma good_empty (X : SchFT K) [IsEmpty X.X] : Good P X :=
  hP.isom _ (SFT.isIso_of_hom _)

lemma good_iff {f : X ⟶ Y} (hf : P f) : Good P X ↔ Good P Y := by
  unfold Good
  rw [← hP.post _ hf, initial.to_comp]

lemma map_iff_good (f : X ⟶ Y) (h : Good P X) : P f ↔ Good P Y := by
  rw [← hP.pre _ (show P (initial.to X) from h), initial.to_comp]
  rfl

lemma of_good (f : X ⟶ Y) (h : Good P X) (k : Good P Y) : P f :=
  (hP.map_iff_good f h).mpr k

lemma good_projective (X : SchFT K) [IsProjective X.π] [Smooth X.π] : Good P X :=
  hP.projective _ (isEmpty_initial_SFT _) inferInstance inferInstance

lemma good_excision {W : SchFT K}
    (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y)
    (h : IsExcision i.hom f.hom) (pb : IsPullback g.hom j.hom i.hom f.hom)
    (hZ : Good P Z) (hY : Good P Y) (hW : Good P W) : Good P X :=
  (hP.map_iff_good i hZ).mp ((hP.excision i f g j h pb).mpr (hP.of_good j hW hY))

lemma excision_open
    (U : X.X.Opens) (f : Y ⟶ X)
    (h : IsNisExcision U.ι f.hom) :
    P (X.openImm U) ↔ P (Y.openImm (f.hom ⁻¹ᵁ U)) :=
  hP.excision _ f _ _ (.inr h) (f.isPullback_openSub U)

lemma open_top (X : SchFT K) : P (X.openImm ⊤) :=
  hP.iso _

lemma good_open (U : X.X.Opens) (h : P (X.openImm U)) :
    Good P (X.openSub U) ↔ Good P X :=
  hP.good_iff h

lemma open_range_iff (f : Y ⟶ X) [IsOpenImmersion f.hom]
    (U : X.X.Opens) (h : Set.range f.hom = U) :
    P f ↔ P (X.openImm U) := by
  let e := IsOpenImmersion.isoOfRangeEq f.hom (X.openImm U).hom
    (h.trans U.range_ι.symm)
  have he : e.hom ≫ (X.openImm U).hom = f.hom :=
    IsOpenImmersion.isoOfRangeEq_hom_fac ..
  let i : Y ≅ X.openSub U := SFT.isoMk e (by
    rw [← (X.openImm U).over, ← Category.assoc, he, f.over])
  have hi : i.hom ≫ X.openImm U = f := SFT.Hom.ext he
  rw [← hi, hP.pre _ (hP.iso i.hom)]

lemma inf_iff (U W A : X.X.Opens) (h : A = U ⊓ W) (l : A ≤ W) :
    P (X.openIncl l) ↔ P ((X.openSub W).openImm (W.ι ⁻¹ᵁ U)) := by
  have : IsOpenImmersion (X.openIncl l).hom :=
    inferInstanceAs (IsOpenImmersion (X.X.homOfLE l))
  apply hP.open_range_iff
  rw [SFT.openIncl_hom]
  subst h
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change ((X.X.homOfLE l) y).val ∈ U
    erw [Scheme.homOfLE_apply]
    exact y.2.1
  · intro hx
    refine ⟨⟨x.1, hx, x.2⟩, ?_⟩
    exact Subtype.ext (Scheme.homOfLE_apply ..)

lemma incl_step {U V W : X.X.Opens} (i : U ≤ V) (j : V ≤ W)
    (h : P (X.openIncl i)) :
    P (X.openIncl (i.trans j)) ↔ P (X.openIncl j) := by
  have e : X.openIncl i ≫ X.openIncl j = X.openIncl (i.trans j) := by
    rw [← cancel_mono (X.openImm W)]
    simp
  rw [← e, hP.pre _ h]

lemma mv (V W : X.X.Opens) :
    P (X.openIncl (le_sup_left : V ≤ V ⊔ W)) ↔
      P (X.openIncl (inf_le_right : V ⊓ W ≤ W)) :=
  hP.excision _ (X.openIncl (le_sup_right : W ≤ V ⊔ W))
    (X.openIncl inf_le_left) _
    (.inr (IsOpenExcision.union V W).isNisExcision)
    (isPullback_opens_inf_le le_sup_left le_sup_right)

/-- To check `P` for an open immersion, it suffices to check after base
change to all opens contained in members of a neighborhood cover of the
complement. -/
lemma open_local (U : X.X.Opens)
    (H : ∀ x : X.X, x ∉ U →
      ∃ W : X.X.Opens, x ∈ W ∧
        ∀ T : X.X.Opens, T ≤ W → P ((X.openSub T).openImm (T.ι ⁻¹ᵁ U))) :
    P (X.openImm U) := by
  let Q (V : X.X.Opens) := ∃ i : U ≤ V, P (X.openIncl i)
  have h0 : Q U := by
    have e : X.openIncl (le_refl U) = 𝟙 _ := by
      rw [← cancel_mono (X.openImm U)]
      simp
    exact ⟨le_rfl, e.symm ▸ hP.iso _⟩
  obtain ⟨V, _, ⟨i, g⟩, hm⟩ := exists_maximal_ge_of_wellFoundedGT Q U h0
  have hv : V = ⊤ := by
    apply top_le_iff.mp
    intro x _
    by_cases hx : x ∈ U
    · exact i hx
    obtain ⟨W, hxW, hW⟩ := H x hx
    -- U ⊓ W → V ⊓ W → W; cancel first arrow.
    have l : U ⊓ W ≤ V ⊓ W := inf_le_inf_right _ i
    have e : U ⊓ W = U ⊓ (V ⊓ W) := by rw [← inf_assoc, inf_eq_left.mpr i]
    have hl : P (X.openIncl l) :=
      (hP.inf_iff U _ _ e _).mpr (hW _ inf_le_right)
    have hVW : Q (V ⊔ W) := by
      refine ⟨i.trans le_sup_left, (hP.incl_step i le_sup_left g).mpr ?_⟩
      rw [hP.mv, ← hP.incl_step l _ hl]
      exact (hP.inf_iff U W _ rfl _).mpr (hW W le_rfl)
    have : W ≤ V := le_sup_right.trans (hm hVW le_sup_left)
    exact this hxW
  subst V
  rw [← X.openIncl_imm i]
  exact (hP.pre _ g).mpr (hP.open_top X)

/-! ## Stabilizing by crossing with a projective line -/

omit hP
open ProjectiveLine

/-- Cross a scheme with a projective line. -/
@[implicit_reducible]
def line (X : SchFT K) : SchFT K where
  X := ProjectiveLine X.X
  π := π X.X ≫ X.π
  sft := by
    have : IsSFT (π X.X) := {}
    infer_instance

def lineMap (f : X ⟶ Y) : line X ⟶ line Y where
  hom := ProjectiveLine.map f.hom
  over := (map_π_assoc f.hom _).trans (by rw [f.over]; rfl)

def lineFunctor (K : Type) [Field K] : SchFT K ⥤ SchFT K where
  obj := line
  map := lineMap
  map_id _ := SFT.Hom.ext (ProjectiveLine.map_id _)
  map_comp _ _ := SFT.Hom.ext (ProjectiveLine.map_comp _ _)

lemma line_cart (f : X ⟶ Y) :
    IsPullback (lineMap f).hom (π X.X) (π Y.X) f.hom :=
  isPullback_map _

lemma line_empty (X : SchFT K) (h : IsEmpty X.X) : IsEmpty (line X).X :=
  ⟨fun x => h.false (π X.X x)⟩

lemma line_cart_map {W : SchFT K}
    {i : Z ⟶ X} {f : Y ⟶ X} {g : W ⟶ Z} {j : W ⟶ Y}
    (pb : IsPullback g.hom j.hom i.hom f.hom) :
    IsPullback (lineMap g).hom (lineMap j).hom (lineMap i).hom (lineMap f).hom := by
  refine .of_right ?_ ?_ (line_cart i).flip
  · rw [(line_cart g).w, (line_cart f).w]
    exact (line_cart j).flip.paste_horiz pb
  · change ProjectiveLine.map _ ≫ ProjectiveLine.map _ =
      ProjectiveLine.map _ ≫ ProjectiveLine.map _
    rw [← ProjectiveLine.map_comp, ← ProjectiveLine.map_comp, pb.w]

include hP

lemma line_stable :
    SchFTInductionHyp (P.inverseImage (lineFunctor K)) where
  isom _ _ := hP.iso _
  twoThree := by
    have := hP.twoThree
    infer_instance
  excision i f g j h pb :=
    hP.excision (lineMap i) (lineMap f) (lineMap g) (lineMap j)
      (h.baseChange (line_cart i).flip (line_cart f).flip) (line_cart_map pb)
  homotopy {X Y} f e h := by
    change P (lineMap f)
    have h1 : IsPullback (lineMap f).hom (π X.X ≫ e.hom) (π Y.X)
        (𝔸(Unit; Y.X) ↘ Y.X) :=
      (line_cart f).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [h])
    have h2 := (AffineSpace.isPullback_map (n := Unit) (π Y.X)).flip
    exact hP.homotopy _ (h1.isoIsPullback _ _ h2) (h1.isoIsPullback_hom_fst _ _ h2)
  projective {X Y} f h hp hs := by
    exact hP.projective (lineMap f) (line_empty X h)
      (by change IsProjective (π Y.X ≫ Y.π); infer_instance)
      (by change Smooth (π Y.X ≫ Y.π); infer_instance)

omit hP

/-- Goodness simultaneously for all predicates satisfying the hypotheses. -/
def AllGood (X : SchFT K) : Prop :=
  ∀ (P : MorphismProperty (SchFT K)), SchFTInductionHyp P → Good P X

lemma AllGood.line (h : AllGood X) :
    AllGood (line X) := by
  intro P hP
  have := line_empty _ (isEmpty_initial_SFT (Sp K))
  exact (hP.map_iff_good (lineMap (initial.to X)) (hP.good_empty _)).mp
    (h _ hP.line_stable)

include hP

lemma good_chart (h : AllGood X) (i : Fin 2) :
    P ((line X).openImm (chart X.X i)) := by
  let q := 𝔸(Unit; X.X) ↘ X.X
  have : IsSFT q := {}
  let A : SchFT K := ⟨_, q ≫ X.π⟩
  let a : A ⟶ line X := ⟨ofAffine X.X i, ofAffine_π_assoc X.X i X.π⟩
  have : IsOpenImmersion a.hom := inferInstanceAs (IsOpenImmersion (ofAffine X.X i))
  let p : A ⟶ X := ⟨q, rfl⟩
  have hp : P p := hP.homotopy p (Iso.refl _) (Category.id_comp q)
  rw [← hP.open_range_iff a _ (range_ofAffine X.X i)]
  exact hP.of_good _ ((hP.good_iff hp).mpr (h _ hP)) (h.line _ hP)

end SchFTInductionHyp

/-! ## Tubular neighborhoods -/

namespace NisTube

variable {X Y Z D E W : Scheme.{0}}

/-- Given an étale map W → X, and an étale space E over a closed locus D of X
embedding in W, shrink W so that the fiber over D is exactly E. -/
lemma shrink
    (d : D ⟶ X) [IsClosedImmersion d]
    (p : E ⟶ D) [Etale p]
    (f : W ⟶ X) [Etale f]
    (s : E ⟶ W) [Mono s]
    (h : s ≫ f = p ≫ d) :
    ∃ (V : W.Opens) (t : E ⟶ V),
      t ≫ V.ι = s ∧ IsPullback t p (V.ι ≫ f) d := by
  let i := pullback.fst f d
  let g := pullback.snd f d
  let j := pullback.lift s p h
  have h₁ : j ≫ i = s := pullback.lift_fst ..
  have h₂ : j ≫ g = p := pullback.lift_snd ..
  have : Mono j := mono_of_mono_fac h₁
  have : Etale (j ≫ g) := by rw [h₂]; infer_instance
  have : Etale j := Etale.of_comp j g
  have : IsOpenImmersion j := IsOpenImmersion.of_flat_of_mono j
  obtain ⟨u, hu, hi⟩ := i.isEmbedding.isInducing.isOpen_iff.mp j.opensRange.isOpen
  let V : W.Opens := ⟨u, hu⟩
  have hv : i ⁻¹ᵁ V = j.opensRange := SetLike.coe_injective hi
  have hs : ⊤ ≤ s ⁻¹ᵁ V := by
    rw [← h₁, Scheme.Hom.comp_preimage, hv]
    exact fun x _ => ⟨x, rfl⟩
  let t := V.liftHom s hs
  have ht : t ≫ V.ι = s := V.liftHom_ι ..
  refine ⟨V, t, ht, ?_⟩
  have hpb : IsPullback t j V.ι i := by
    apply IsOpenImmersion.isPullback
    · rw [h₁, ht]
    · rw [V.opensRange_ι, hv]
  rw [← h₂]
  exact hpb.paste_vert (.of_hasPullback ..)

def CoversComplement (d : D ⟶ X) (U : X.Opens) : Prop :=
  ∀ {k : Type} [Field k] (x : X.pt k), x.support ∉ U → x ∈ Set.range d.pt

lemma transfer
    {d : D ⟶ X} {U : X.Opens} (hd : CoversComplement d U)
    {p : E ⟶ D}
    {f : Y ⟶ X} {a : W ⟶ Y} [Etale a]
    {s : E ⟶ Y} {t : E ⟶ W} (ha : t ≫ a = s)
    (hs : IsPullback s p f d)
    (ht : IsPullback t p (a ≫ f) d) :
    IsNisExcision (f ⁻¹ᵁ U).ι a := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro k _ y hy
  rw [Scheme.pt.mem_range_pt_iff, Scheme.Opens.range_ι] at hy
  obtain ⟨x, hx⟩ := hd (f.pt y) hy
  have e : y.hom ≫ f = x.hom ≫ d := congrArg Scheme.pt.hom hx.symm
  refine ⟨⟨hs.lift _ _ e ≫ t⟩, Scheme.pt.ext ?_, ?_⟩
  · change (hs.lift _ _ e ≫ t) ≫ a = _
    rw [Category.assoc, ha, hs.lift_fst]
  intro w hw
  have hwa : w.hom ≫ a = y.hom := congrArg Scheme.pt.hom hw
  have e' : w.hom ≫ a ≫ f = x.hom ≫ d := by rw [← Category.assoc, hwa, e]
  have el : hs.lift _ _ e = ht.lift _ _ e' :=
    hs.hom_ext (by rw [hs.lift_fst, ← ha, ht.lift_fst_assoc, hwa])
      (by rw [hs.lift_snd, ht.lift_snd])
  apply Scheme.pt.ext
  change w.hom = hs.lift _ _ e ≫ t
  rw [el, ht.lift_fst]

/-- Common Nisnevich neighborhood of two étale neighborhoods with
isomorphic fibers over a closed locus. The neighborhood may be taken
open in their fiber product. -/
lemma common
    {d : D ⟶ X} [IsClosedImmersion d] {U : X.Opens}
    (hd : CoversComplement d U)
    {f : Y ⟶ X} [Etale f] {g : Z ⟶ X} [Etale g]
    {s : E ⟶ Y} {t : E ⟶ Z} {p : E ⟶ D}
    (hs : IsPullback s p f d) (ht : IsPullback t p g d)
    {a : W ⟶ Y} {b : W ⟶ Z} (h : IsPullback a b f g) :
    ∃ V : W.Opens, IsNisExcision (f ⁻¹ᵁ U).ι (V.ι ≫ a) ∧
      IsNisExcision (g ⁻¹ᵁ U).ι (V.ι ≫ b) := by
  have : Etale p :=
    MorphismProperty.of_isPullback (P := @Etale) hs inferInstance
  have : Etale a := MorphismProperty.of_isPullback (P := @Etale) h.flip inferInstance
  have : Etale b := MorphismProperty.of_isPullback (P := @Etale) h inferInstance
  have : IsClosedImmersion s :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hs.flip inferInstance
  let l : E ⟶ W := h.lift s t (hs.w.trans ht.w.symm)
  have la : l ≫ a = s := h.lift_fst ..
  have lb : l ≫ b = t := h.lift_snd ..
  have : Mono l := mono_of_mono_fac la
  obtain ⟨V, v, ev, hv⟩ := shrink d p (a ≫ f) l (by rw [← Category.assoc, la, hs.w])
  refine ⟨V, ?_, ?_⟩
  · refine transfer hd (t := v) ?_ hs ?_
    · rw [← Category.assoc, ev, la]
    · rw [Category.assoc]; exact hv
  · refine transfer hd (t := v) ?_ ht ?_
    · rw [← Category.assoc, ev, lb]
    · rw [Category.assoc, ← h.w]; exact hv

end NisTube

namespace SchFTInductionHyp

variable {K : Type} [Field K] {X Y Z : SchFT K}
  {P : MorphismProperty (SchFT K)} (hP : SchFTInductionHyp P)

include hP

/-- With a common closed fiber, the complements are interchangeable. -/
lemma etale_iff
    {D E : Scheme.{0}}
    {d : D ⟶ X.X} [IsClosedImmersion d] {U : X.X.Opens}
    (hd : NisTube.CoversComplement d U)
    (f : Y ⟶ X) [Etale f.hom] (g : Z ⟶ X) [Etale g.hom]
    {s : E ⟶ Y.X} {t : E ⟶ Z.X} {p : E ⟶ D}
    (hs : IsPullback s p f.hom d) (ht : IsPullback t p g.hom d) :
    P (Y.openImm (f.hom ⁻¹ᵁ U)) ↔ P (Z.openImm (g.hom ⁻¹ᵁ U)) := by
  have h := SFT.pullback_hom f g
  obtain ⟨V, h₁, h₂⟩ := NisTube.common hd hs ht h
  let v := (pullback f g).openImm V
  rw [hP.excision_open _ (v ≫ _) h₁,
      hP.excision_open _ (v ≫ _) h₂]
  simp only [SFT.comp_hom, ← Scheme.Hom.comp_preimage]
  rw [Category.assoc, h.w, Category.assoc]

open ProjectiveLine

/-- Tubular case of `etale_iff`: for an étale map to the projective
line, if its zero fiber is universally good then removing this fiber
satisfies the predicate. -/
lemma tubular
    (f : Y ⟶ line X) [Etale f.hom]
    (p : Z ⟶ X) {s : Z.X ⟶ Y.X}
    (hs : IsPullback s p.hom f.hom (zero X.X))
    (hz : AllGood Z) :
    P (Y.openImm (f.hom ⁻¹ᵁ chart X.X 1)) := by
  have : Etale p.hom := MorphismProperty.of_isPullback (P := @Etale) hs inferInstance
  have : Etale (lineMap p).hom :=
    MorphismProperty.of_isPullback (P := @Etale) (line_cart p).flip inferInstance
  have hd : NisTube.CoversComplement (zero X.X) (chart X.X 1) :=
    fun x hx => ⟨_, (eq_center_pt_of_notMem x zero_ne_one hx).symm⟩
  rw [hP.etale_iff hd f (lineMap p) hs (isPullback_center_map 0 _)]
  have e : (lineMap p).hom ⁻¹ᵁ chart X.X 1 = chart Z.X 1 :=
    map_preimage_chart ..
  rw [e]
  exact hP.good_chart hz 1

/-! ## Universally removable subsets -/

omit hP

/-- Removing the complement of this open always satisfies every induction
predicate, even after passing to an étale neighborhood. -/
def Removable (X : SchFT K) (U : X.X.Opens) : Prop :=
  ∀ (P : MorphismProperty (SchFT K)), SchFTInductionHyp P →
    ∀ {Y : SchFT K} (f : Y ⟶ X), Etale f.hom →
      P (Y.openImm (f.hom ⁻¹ᵁ U))

lemma removable_top (X : SchFT K) : Removable X ⊤ :=
  fun _ h _ _ _ => h.open_top _

variable {U V : X.X.Opens}

lemma Removable.preimage (h : Removable X U) (f : Y ⟶ X) [Etale f.hom] :
    Removable Y (f.hom ⁻¹ᵁ U) := by
  intro P hP Z g hg
  exact h P hP (g ≫ f) (by rw [SFT.comp_hom]; infer_instance)

lemma Removable.apply (h : Removable X U)
    (hP : SchFTInductionHyp P) :
    P (X.openImm U) :=
  h _ hP (𝟙 X) (by rw [SFT.id_hom]; infer_instance)

lemma Removable.iff_good
    (h : Removable X U) (f : Y ⟶ X) [IsOpenImmersion f.hom]
    (e : Set.range f.hom = U) :
    AllGood Y ↔ AllGood X :=
  forall_congr' fun _ =>
    imp_congr_right fun hP => hP.good_iff ((hP.open_range_iff f _ e).mpr (h.apply hP))

lemma Removable.inf
    (hu : Removable X U) (hv : Removable X V) :
    Removable X (U ⊓ V) := by
  intro P hP Y f hf
  rw [Scheme.Hom.preimage_inf,
    ← Y.openIncl_imm (inf_le_right (a := f.hom ⁻¹ᵁ U) (b := f.hom ⁻¹ᵁ V)),
    hP.post _ (hv _ hP _ hf),
    hP.inf_iff (f.hom ⁻¹ᵁ U) _ _ rfl]
  exact hu.preimage f _ hP (Y.openImm _) inferInstance

lemma removable_iInf {ι : Type*} [Finite ι] (U : ι → X.X.Opens)
    (h : ∀ i, Removable X (U i)) :
    Removable X (⨅ i, U i) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, Removable X (⨅ i ∈ s, U i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using removable_top X
  | @insert i s _ ih =>
    rw [Finset.iInf_insert]
    exact (h i).inf ih

lemma removable_local
    (h : ∀ x : X.X, x ∉ U →
      ∃ W : X.X.Opens, x ∈ W ∧ Removable (X.openSub W) (W.ι ⁻¹ᵁ U)) :
    Removable X U := by
  intro P hP Y f hf
  apply hP.open_local
  intro y hy
  obtain ⟨W, hw, k⟩ := h (f.hom y) hy
  refine ⟨f.hom ⁻¹ᵁ W, hw, fun T hT => ?_⟩
  let g := f.openSub T W hT
  have e : g.hom ≫ W.ι = T.ι ≫ f.hom :=
    congrArg SFT.Hom.hom (f.openSub_imm T W hT)
  have : Etale (g.hom ≫ W.ι) := by rw [e]; infer_instance
  rw [← Scheme.Hom.comp_preimage, ← e, Scheme.Hom.comp_preimage]
  exact k _ hP g (Etale.of_comp _ W.ι)

/-- Tubular criterion for a projective line. -/
lemma removable_line
    (good : ∀ {Y : SchFT K} (p : Y ⟶ X), Etale p.hom → AllGood Y) :
    Removable (line X) (chart X.X 1) := by
  intro P hP Y f hf
  let z : X ⟶ line X := ⟨zero X.X, by
    change zero X.X ≫ π X.X ≫ X.π = _
    rw [center_π_assoc]⟩
  have hs := SFT.pullback_hom f z
  exact hP.tubular f (pullback.snd f z) hs
    (good _ (MorphismProperty.of_isPullback (P := @Etale) hs inferInstance))

/-- Tubular criterion applied to an étale map to an affine line. -/
lemma removable_chart
    (good : ∀ {Y : SchFT K} (p : Y ⟶ X), Etale p.hom → AllGood Y)
    (f : Y.X ⟶ 𝔸(Unit; X.X)) [Etale f]
    (h : f ≫ 𝔸(Unit; X.X) ↘ X.X ≫ X.π = Y.π) :
    Removable Y (Y.X.basicOpen (f.appTop (AffineSpace.coord X.X ()))) := by
  let g : Y ⟶ line X := ⟨f ≫ ofAffine X.X 0, by
    change _ ≫ π X.X ≫ X.π = _
    rw [Category.assoc, ofAffine_π_assoc, h]⟩
  have : Etale g.hom := inferInstanceAs (Etale (f ≫ ofAffine X.X 0))
  have k := (removable_line good).preimage g
  change Removable _ ((f ≫ _) ⁻¹ᵁ _) at k
  rw [Scheme.Hom.comp_preimage, preimage_ofAffine _ zero_ne_one,
    Scheme.preimage_basicOpen] at k
  exact k

end SchFTInductionHyp
end OAI.NumberTheory.Transcendence
