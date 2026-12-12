module

public import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
public import OAI.NumberTheory.Transcendence.Geo.Ncf.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat

/-! # Spreading out finite diagrams of schemes

Also an application: spreading `Ncf` and associated diagrams.
-/

@[expose] public section
noncomputable section
open Filter CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower

universe u v w

/-! ## Diagrams -/

section
variable {I : Type u} [Preorder I] {J : Type v} [Category.{w} J]

/-- A cartesian system of diagrams, with fp objects. -/
structure DiagramSeq (S : Tower I) (F : ∀ i, J ⥤ SFT (S.obj i)) where
  fp (i : I) (j : J) : IsFP ((F i).obj j).π
  cart {i k : I} (h : i ≤ k) : SFT.CartNat (S.map h) (F k) (F i)
  cart_refl (i : I) (j : J) : ((cart (le_refl i)).app j).hom = 𝟙 _
  cart_comp {i k l : I} (h : i ≤ k) (g : k ≤ l) (j : J) :
    ((cart g).app j).hom ≫ ((cart h).app j).hom = ((cart (h.trans g)).app j).hom

namespace DiagramSeq

section
variable {S : Tower I} {F : ∀ i, J ⥤ SFT (S.obj i)} (u : S.DiagramSeq F)

@[implicit_reducible] def tower (j : J) : Tower I where
  obj i := ((F i).obj j).X
  map h := ((u.cart h).app j).hom
  map_refl _ := u.cart_refl _ _
  map_comp _ _ := u.cart_comp _ _ _

lemma cartesian (j : J) : (u.tower j).Cartesian S (fun i => ((F i).obj j).π) :=
  fun _ _ h => ((u.cart h).app j).pb

include u in
lemma lfp (j : J) (i : I) : LocallyOfFinitePresentation ((F i).obj j).π :=
  (u.fp i j).toLocallyOfFinitePresentation

lemma cartesian_map {j l : J} (f : j ⟶ l) :
    (u.tower j).Cartesian (u.tower l) (fun i => ((F i).map f).hom) :=
  fun _ _ h => ((u.cart h).comm f).pb

include u in
lemma fp_map {j l : J} (f : j ⟶ l) (i : I) : IsFP ((F i).map f).hom := by
  have : IsFP (((F i).map f).hom ≫ ((F i).obj l).π) := by
    rw [SFT.Hom.over]; exact u.fp i j
  exact IsFP.of_comp _ ((F i).obj l).π

instance [OrderTop I] [Stages I] [S.Good] (j : J) : (u.tower j).Good :=
  (u.cartesian j).good fun i => u.fp i j

@[implicit_reducible] def reindex {K : Type u} [Preorder K] (r : K → I) (hr : Monotone r) :
    (S.reindex r hr).DiagramSeq (fun i => F (r i)) where
  fp _ := u.fp _
  cart h := u.cart (hr h)
  cart_refl _ := u.cart_refl _
  cart_comp _ _ := u.cart_comp _ _

end

variable {c d : I}

@[implicit_reducible] def resScope {S : Tower (Scope c)}
    {F : ∀ i, J ⥤ SFT (S.obj i)} (u : S.DiagramSeq F) (h : c ≤ d) :
    (S.resScope h).DiagramSeq (fun i => F (i.up h)) := u.reindex ..

variable {S : Tower (WithTop I)} {F : ∀ i : Scope c, J ⥤ SFT (S.obj i.idx)}

def unif (u : (S.onScope c).DiagramSeq F) (j : J) : Unif S (fun i => (F i).obj j) where
  fp _ := u.fp _ _
  cart h := (u.cart h).app j
  cart_refl _ := u.cart_refl _ _
  cart_comp _ _ := u.cart_comp _ _ _

lemma hom (u : (S.onScope c).DiagramSeq F) {j k : J} (f : j ⟶ k) :
    (u.unif j).Hom (u.unif k) (fun i => (F i).map f) :=
  fun _ _ h => (u.cart h).comm f

def ofUnif (u : ∀ j, Unif S (fun i => (F i).obj j))
    (hu : ∀ ⦃j k : J⦄ (f : j ⟶ k), (u j).Hom (u k) (fun i => (F i).map f)) :
    (S.onScope c).DiagramSeq F where
  fp i j := (u j).fp i
  cart h := ⟨fun j => (u j).cart h, fun f => hu f h⟩
  cart_refl _ j := (u j).cart_refl _
  cart_comp _ _ j := (u j).cart_comp _ _

end DiagramSeq

/-- Lift a finite diagram with fp objects. -/
lemma lift_diagram [IsDirectedOrder I] [Finite J] [∀ j k : J, Finite (j ⟶ k)]
    {c : I} (T : Tower (Scope c)) [T.Good] (F : J ⥤ SFT (T.obj ⊤))
    (fp : ∀ j, IsFP (F.obj j).π) :
    From c fun d h => Lifts (fun i : Scope d => J ⥤ SFT (T.obj (i.up h))) F
      (fun G => Nonempty ((T.resScope h).DiagramSeq G)) := by
  obtain ⟨S, _, rfl⟩ := T.exists_extension
  refine (From.all (fun j => spread_obj_from S (F.obj j) (fp j) c)).bind fun a _ ha => ?_
  unfold Lifts at ha
  choose X hX using ha
  let u j := (hX j).some
  refine (From.all (fun j => From.all (fun k => From.all (fun f : j ⟶ k =>
    (u j).spread_hom (u k) (F.map f))))).bind fun b h hb => ?_
  unfold Lifts at hb
  choose M hM using hb
  let v j := (u j).res h
  have id := eventually_all.mpr fun j =>
    (hM _ _ (𝟙 j)).eq (v j).hom_id (F.map_id j)
  have comp := eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun l =>
    eventually_all.mpr fun f : j ⟶ k => eventually_all.mpr fun g : k ⟶ l =>
    (hM _ _ (f ≫ g)).eq ((hM _ _ f).comp (hM _ _ g)) (F.map_comp f g)
  refine (id.and comp).from_scope.mono fun d g hd => ?_
  let G (i : Scope d) : J ⥤ SFT (S.obj i.idx) := {
    obj j := (X j).val ((i.up g).up h)
    map f := (M _ _ f).val (i.up g)
    map_id := (hd i).1
    map_comp := (hd i).2 _ _ _
  }
  exact .intro G rfl ⟨DiagramSeq.ofUnif (F := G) (fun j => (v j).res g)
    (fun _ _ f => (hM _ _ f).res g)⟩

end

/-! ## Normal crossings families -/

variable {I : Type} [Preorder I] {ι : Type} [Fintype ι] {m : ι → ℕ}
    {J : Type v} [Category.{w} J]

section
variable [OrderTop I] [Stages I]
    {S T : Tower I} [S.Good] [T.Good] {s : ∀ i, S.obj i ⟶ T.obj i}
    (hs : S.Cartesian T s) (hl : ∀ i, LocallyOfFinitePresentation (s i))
    {D : ∀ i, (S.obj i).IdealSheafData} (hd : S.IdealSeq D)

lemma spread_nat_unit (n : ℕ) (h : ∀ z, IsUnit (n : (T.obj ⊤).Os z)) :
    ∀ᶠ i in stages I, ∀ z, IsUnit (n : (T.obj i).Os z) := by
  refine eventually_forall_open_cart _ (.of_forall fun i => ⟨?_, ?_⟩) h
  · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hr := (T.obj i).mem_regAtSubring.mp
      (natCast_mem ((T.obj i).regAtSubring x) n)
    exact hr.eventually_isUnit hx
  · intro j g x
    rw [← isUnit_map_iff ((T.map g).mapOs x), map_natCast]

include hs hl hd

lemma Cartesian.spread_ncfBase (h : NcfBase (s ⊤) (D ⊤)) :
    ∀ᶠ i in stages I, NcfBase (s i) (D i) := by
  filter_upwards [hs.spread_snc hl (D := fun i (_ : Unit) => D i) (fun _ => hd) h.snc,
    hs.spread_rdim hl (· = 1) h.snc.smooth h.rdim]
    with i h₁ h₂ using ⟨h₁, h₂⟩

lemma Cartesian.spread_ncfShape (h : NcfShape (s ⊤) (D ⊤) m) :
    ∀ᶠ i in stages I, NcfShape (s i) (D i) m := by
  filter_upwards [hs.spread_ncfBase hl hd h.base,
    eventually_all.mpr (fun l => spread_nat_unit _ (h.unit l))]
    with i h₁ h₂ using ⟨h₁, h.pos, h₂⟩

lemma Cartesian.spread_ncf {X : Tower I} [X.Good] {f : ∀ i, X.obj i ⟶ S.obj i}
    (hf : X.Cartesian S f) (hfl : ∀ i, LocallyOfFinitePresentation (f i))
    {V : ∀ i, ι → (X.obj i).IdealSheafData}
    (hv : ∀ l, X.IdealSeq (fun i => V i l))
    (h : Ncf (s ⊤) (D ⊤) m (f ⊤) (V ⊤)) :
    ∀ᶠ i in stages I, Ncf (s i) (D i) m (f i) (V i) := by
  filter_upwards [
    hs.spread_ncfShape hl hd h.shape,
    (hf.comp hs).spread_snc (fun _ => inferInstance) (D := V) hv h.snc,
    (hd.comap hf.natural).eventually_eq
      (IdealSeq.prod Finset.univ (fun l => (hv l).pow (m l))) h.divisor,
    hf.spread_smoothOn hfl (hd.logic_support.not.preimage hf.natural)
      (fun i => (D i).support.isClosed.isOpen_compl.preimage (f i).continuous) h.smooth]
    with i h₀ h₁ h₂ h₃ using ⟨h₀, h₁, h₂, h₃⟩

lemma Cartesian.spread_ncfDiagram [Finite J] [∀ j k : J, Finite (j ⟶ k)]
    {F : ∀ i, J ⥤ SFT (S.obj i)} (u : S.DiagramSeq F)
    {V : ∀ i j, ι → ((F i).obj j).X.IdealSheafData}
    (hv : ∀ j l, (u.tower j).IdealSeq (fun i => V i j l))
    (h : NcfDiagram (s ⊤) (D ⊤) m (F ⊤) (V ⊤)) :
    ∀ᶠ i in stages I, NcfDiagram (s i) (D i) m (F i) (V i) := by
  have he := eventually_all.mpr fun j => eventually_all.mpr fun k =>
    eventually_all.mpr fun f : j ⟶ k => eventually_all.mpr fun l =>
    ((hv k l).comap (u.cartesian_map f).natural).eventually_eq (hv j l) (h.comap f l)
  filter_upwards [
    hs.spread_ncfShape hl hd h.shape,
    eventually_all.mpr (fun j =>
      hs.spread_ncf hl hd (u.cartesian j) (u.lfp j) (V := fun i => V i j) (hv j) (h.ncf j)),
    eventually_all.mpr (fun j =>
      (u.cartesian j).spread @IsProjective (u.lfp j) (h.projective j)), he]
    with i h₀ h₁ h₂ h₃ using ⟨h₀, h₁, h₂, h₃ _ _⟩

end

/-- The data part of a normal crossings diagram (diagram and vertical labels). -/
structure Labelled (J : Type v) [Category.{w} J] (ι : Type) (S : Scheme.{0}) where
  F : J ⥤ SFT S
  V : ∀ j, ι → (F.obj j).X.IdealSheafData

/-- Lift a normal crossings diagram along a family of bases. -/
lemma Cartesian.lift_ncfDiagram [Finite J] [∀ j k : J, Finite (j ⟶ k)]
    [IsDirectedOrder I] {c : I}
    {S T : Tower (Scope c)} [S.Good] [T.Good] {s : ∀ i, S.obj i ⟶ T.obj i}
    (hs : S.Cartesian T s) (hl : ∀ i, LocallyOfFinitePresentation (s i))
    {D : ∀ i, (S.obj i).IdealSheafData} (hd : S.IdealSeq D)
    {F : J ⥤ SFT (S.obj ⊤)} {V : ∀ j, ι → (F.obj j).X.IdealSheafData}
    (h : NcfDiagram (s ⊤) (D ⊤) m F V) :
    From c fun d g =>
      Lifts (fun i : Scope d => Labelled J ι (S.obj (i.up g))) ⟨F, V⟩ fun L =>
      (∃ u : (S.resScope g).DiagramSeq (fun i => (L i).F),
        ∀ j l, (u.tower j).IdealSeq (fun i => (L i).V j l)) ∧
      ∀ i, NcfDiagram (s (i.up g)) (D (i.up g)) m (L i).F (L i).V := by
  have fp (j) : IsFP (F.obj j).π := by
    have := (h.ncf j).snc.smooth
    have : IsFP ((F.obj j).π ≫ s ⊤) := .mk
    exact IsFP.of_comp _ (s ⊤)
  refine (S.lift_diagram F fp).bind ?_
  rintro a g ⟨F', ⟨u⟩⟩
  refine (From.all (fun j => From.all (fun l =>
    lift_ideal (X := u.tower j) ((h.ncf j).snc.fg l)))).bind fun b g' hb => ?_
  unfold Lifts at hb
  choose W hw using hb
  refine ((hs.resScope (g.trans g')).spread_ncfDiagram (fun _ => hl _) (hd.resScope _)
    (u.resScope g') (V := fun i j l => (W j l).val i) hw h).from_scope.mono fun d g'' hd => ?_
  refine .intro (fun i =>
    ⟨F'.val ((i.up g'').up g'), fun j l => (W j l).val (i.up g'')⟩) rfl ⟨?_, hd⟩
  exact ⟨u.resScope (g'.trans g''), fun j l => (hw j l).resScope g''⟩

end OAI.NumberTheory.Transcendence.Spread.Tower
