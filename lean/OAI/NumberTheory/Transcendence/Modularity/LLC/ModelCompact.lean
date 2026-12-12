module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelRigid
public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilTheory

/-!
# Compactification and extending deck maps

Using normality of each interior chart, compactify to a finite flat
normal cover of the j-line over ℤ.

Each interior chart involves a choice of auxiliary level d; we can
take 4 or 5 dividing m. We show there are canonical isomorphisms of
all such compactifications identifying the moduli interpretations
on overlaps of charts. Similarly we have deck maps for changes of
marking and level.

This yields the compactified full-level modular curve with moduli
interpretation on the union of the charts.

Proof: for any two such compactifications the deck map extends to
the whole surface from the generic-point moduli interpretation by
normality. Where the auxiliary level of the target is invertible on
the source chart, this map respects moduli; indeed this reduces
(via representability) to equality of two morphisms, which can be
checked on generic points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.ModelProof

open CategoryTheory AlgebraicGeometry

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {l m n : Lvl}


lemma max_gen {X : Scheme} (j : X ⟶ POne) [Flat j] [LocallyQuasiFinite j] (x : X) :
    ∃ y : X, IsMax y ∧ y ⤳ x := by
  obtain ⟨y,hs,he⟩ := Flat.generalizingMap j (genericPoint_specializes (j x))
  refine ⟨y, ?_, hs⟩
  rwa [← Order.coheight_eq_zero, ← coheight_map j, POne.coheight_zero]

open Limits in
lemma ext_gen {X Y : Scheme} [AlgebraicGeometry.IsReduced X] [IsSeparated (toZ Y)]
    (j : X ⟶ POne) [Flat j] [LocallyQuasiFinite j]
    {f g : X ⟶ Y}
    (h : ∀ {K : Type} [Field K] (x : X.pt K), IsMax x.support → f.pt x = g.pt x) :
    f = g := by
  suffices IsDominant (equalizer.ι f g) from
    ext_of_isDominant_of_isSeparated (toZ Y) (Subsingleton.elim ..) _ (equalizer.condition f g)
  constructor
  intro x
  obtain ⟨y,hy,hs⟩ := max_gen j x
  let a := X.ptRes y
  have ha : a.support = y := Scheme.pt.support_ptRes _
  have hh : a.hom ≫ f = a.hom ≫ g := congrArg Scheme.pt.hom (h a (by rwa [ha]))
  refine hs.mem_closed isClosed_closure (subset_closure ⟨equalizer.lift a.hom hh
    (IsLocalRing.closedPoint _), ?_⟩)
  erw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
  exact ha

/-- Change of marking and level. -/
abbrev act (h : m ≤ n) (g : GLMark m) (α : Mark n R) : Mark m R :=
  (α.restrict (Lvl.dvd_iff_le.mpr h)).change g

lemma act_one (α : Mark n R) : act (le_refl n) 1 α = α := by simp [act]

lemma act_act (h : m ≤ n) (g : GLMark m) (k : l ≤ m) (g' : GLMark l) (α : Mark n R) :
    act k g' (act h g α) = act (k.trans h) (GLMark.red k g * g') α := by
  unfold act
  rw [Mark.restrict_change, Mark.restrict_restrict, Mark.change_change]
  rfl

def actIso (h : m ≤ n) (g : GLMark m) {α β : Mark n R} (e : α.Iso β) :
    (act h g α).Iso (act h g β) :=
  (e.restrict _).change _

structure Compact (m : Lvl) where
  aux : TNF.Aux
  dvd : aux.n ∣ (m:ℕ)
  D : (Chart.mk m aux dvd).Interior
  X : Scheme
  inc : D.scheme ⟶ X
  j : X ⟶ POne
  square : IsPullback inc D.j j (Chart.mk m aux dvd).inc
  normal : Surface.IsNormal X
  finite : IsFinite j
  flat : Flat j

namespace Compact

attribute [instance] finite flat

lemma exists_good [Surface.Theory] [EC.LiftTheory] (h : m.Good R) :
    ∃ C : Compact m, IsUnit (C.aux.n : R) := by
  obtain ⟨d,hd,hu⟩ := Chart.exists_of_good h
  let c := Chart.mk m d hd
  let D := c.interior
  obtain ⟨X,i,j,hn,hf,hfl,sq⟩ := Surface.Theory.compactify c.inc D.j D.isNormal
    (by simp [← Order.coheight_eq_zero,D.coheight])
  exact ⟨⟨d,hd,D,X,i,j,sq,hn,hf,hfl⟩,hu⟩

def standard [Surface.Theory] [EC.LiftTheory] (m : Lvl) : Compact m :=
  (exists_good (m.good_rat ℚ)).choose

variable (C : Compact m)

abbrev chart : Chart := ⟨m,C.aux,C.dvd⟩

instance : IsOpenImmersion C.inc :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) C.square.flip inferInstance

instance : IsProper (toZ C.X) := by rw [← comp_toZ C.j]; infer_instance
instance : Flat (toZ C.X) := by rw [← comp_toZ C.j]; infer_instance

instance : IsLocallyNoetherian C.X :=
  LocallyOfFiniteType.isLocallyNoetherian (toZ C.X)

instance : AlgebraicGeometry.IsReduced C.X :=
  @isReduced_of_isReduced_stalk _ (fun x => by
    have := (C.normal x).1
    exact (inferInstance : _root_.IsReduced (C.X.Os x)))

instance : Nonempty C.X := by
  obtain ⟨x,_⟩ := C.chart.fin_inc (R := ℚ)
    (Nat.cast_ne_zero.mpr (NeZero.ne _)).isUnit 0
  obtain ⟨y,_⟩ := C.D.j.surjective x.support
  exact ⟨C.inc y⟩

lemma max_iff (x : C.X.pt K) :
    IsMax x.support ↔ (C.j.pt x).support = genericPoint POne := by
  rw [← Order.coheight_eq_zero, ← coheight_map C.j,
    POne.coheight_zero, Scheme.pt.support_pt]

/-- The moduli interpretation via the given chart. -/
def On (x : C.X.pt R) (α : Mark m R) : Prop :=
  ∃ y, C.inc.pt y = x ∧ Nonempty ((C.D.mark y).Iso α)

lemma on_mark (y : C.D.scheme.pt R) : C.On (C.inc.pt y) (C.D.mark y) :=
  ⟨y,rfl,⟨.refl _⟩⟩

lemma exists_on (hu : IsUnit (C.aux.n : R)) {α : Mark m R} (h : α.Admissible) :
    ∃ x, C.On x α :=
  let ⟨y,he⟩ := C.D.mark_onto hu h
  ⟨_,y,rfl,he⟩

lemma exists_on_mark (hu : IsUnit (C.aux.n : R)) {x : C.X.pt R} {a}
    (h : C.j.pt x = POne.fin a) :
    ∃ α, C.On x α := by
  obtain ⟨y,hy⟩ := C.chart.fin_inc hu a
  have := C.on_mark (C.square.ptLift x y (h.trans hy.symm))
  rw [C.square.ptLift_fst] at this
  exact ⟨_,this⟩

lemma aux_unit [CharZero K] : IsUnit (C.aux.n : K) :=
  (Nat.cast_ne_zero.mpr (NeZero.ne _)).isUnit

variable {C}

lemma charZero {x : C.X.pt K} (hx : IsMax x.support) : CharZero K :=
  POne.charZero_of_generic _ ((C.max_iff _).mp hx)

lemma exists_on_gen {x : C.X.pt K} (hx : IsMax x.support) : ∃ α, C.On x α := by
  have := charZero hx
  obtain ⟨a,ha⟩ := (POne.support_mem (C.j.pt x)).mp
    (by rw [(C.max_iff _).mp hx]; exact POne.generic_mem)
  exact C.exists_on_mark C.aux_unit ha

namespace On
variable {x y : C.X.pt R} {α β : Mark m R}

lemma adm (h : C.On x α) : α.Admissible :=
  let ⟨_,_,⟨e⟩⟩ := h
  (C.D.mark_adm _).iso e

lemma unit (h : C.On x α) : IsUnit (C.aux.n : R) :=
  let ⟨z,_⟩ := h; C.D.unit z

lemma eq_j (h : C.On x α) : C.j.pt x = POne.fin α.E.j := by
  obtain ⟨_,rfl,⟨e⟩⟩ := h
  rw [← Scheme.pt.pt_comp,C.square.w, ← Chart.Interior.absJ,C.D.mark_j,e.iso.j]

lemma iso (h : C.On x α) (e : α.Iso β) : C.On x β :=
  let ⟨_,hx,⟨g⟩⟩ := h; ⟨_,hx,⟨g.trans e⟩⟩

lemma map (h : C.On x α) (f : R →+* S) : C.On (x.map f) (α.map f) := by
  obtain ⟨_,rfl,⟨e⟩⟩ := h
  exact ⟨_, Scheme.pt.pt_map .., by rw [C.D.mark_map]; exact ⟨e.map f⟩⟩

lemma unique (h : C.On x α) (h' : C.On y α) : x = y := by
  obtain ⟨_,rfl,⟨e⟩⟩ := h
  obtain ⟨_,rfl,⟨g⟩⟩ := h'
  rw [C.D.mark_inj _ _ (e.trans g.symm)]

lemma iso_nonempty (h : C.On x α) (h' : C.On x β) : Nonempty (α.Iso β) := by
  obtain ⟨_,rfl,⟨e⟩⟩ := h
  obtain ⟨_,hx,⟨g⟩⟩ := h'
  obtain rfl := C.inc.pt_injective hx
  exact ⟨e.symm.trans g⟩

end On

/-! ## Deck maps -/

section
variable [Surface.Theory] (B : Compact n) (C : Compact m) (h : m ≤ n) (g : GLMark m)

lemma exists_deck : ∃ f : B.X ⟶ C.X, f ≫ C.j = B.j ∧
    ∀ {K : Type} [Field K] {x : B.X.pt K} {α}, IsMax x.support → B.On x α →
      C.On (f.pt x) (act h g α) := by
  have aux (x : B.X) (hx : IsMax x) : ∃ y : C.X.pt (B.X.residueField x),
      ∃ α, B.On (B.X.ptRes x) α ∧ C.On y (act h g α) := by
    have hm : IsMax (B.X.ptRes x).support := by rwa [Scheme.pt.support_ptRes]
    have := charZero hm
    obtain ⟨α,ha⟩ := exists_on_gen hm
    obtain ⟨y,hy⟩ := C.exists_on (α := act h g α) C.aux_unit ((ha.adm.restrict _).change _)
    exact ⟨y,_,ha,hy⟩
  choose y β ha hy using aux
  obtain ⟨f,hj,hf⟩ := Surface.Theory.lift B.normal B.j C.j y
    (fun x hx => (hy x hx).eq_j.trans (ha x hx).eq_j.symm)
  refine ⟨f,hj,?_⟩
  intro K _ x α hx hxα
  have hb := (ha _ hx).map x.evalRes
  have hc := (hy _ hx).map x.evalRes
  rw [Scheme.pt.ptRes_map_evalRes] at hb
  rw [← hf, ← Scheme.pt.pt_map, Scheme.pt.ptRes_map_evalRes] at hc
  obtain ⟨e⟩ := hb.iso_nonempty hxα
  exact hc.iso (actIso h g e)

def deck : B.X ⟶ C.X := (B.exists_deck C h g).choose

lemma deck_j : B.deck C h g ≫ C.j = B.j :=
  (B.exists_deck C h g).choose_spec.1

variable {B}

lemma deck_max {x : B.X.pt K} (hx : IsMax x.support) :
    IsMax ((B.deck C h g).pt x).support := by
  rwa [C.max_iff, ← Scheme.pt.pt_comp, deck_j, ← B.max_iff]

lemma On.deck_max {x : B.X.pt K} {α} (hx : IsMax x.support) (ha : B.On x α) :
    C.On ((B.deck C h g).pt x) (act h g α) :=
  (B.exists_deck C h g).choose_spec.2 hx ha

/-- Deck law at universal-overlap points. -/
lemma On.deck_open {x : B.X.pt R} [IsOpenImmersion x.hom] {α}
    (hu : IsUnit (C.aux.n : R)) (ha : B.On x α) :
    C.On ((B.deck C h g).pt x) (act h g α) := by
  obtain ⟨y,hy⟩ := C.exists_on (α := act h g α) hu ((ha.adm.restrict _).change _)
  suffices (B.deck C h g).pt x = y by rwa [this]
  have := isReduced_of_isOpenImmersion x.hom
  apply Scheme.pt.ext
  apply ext_gen (x.hom ≫ B.j)
  intro K _ z hz
  obtain ⟨i,rfl⟩ : ∃ i, z = Sp.pt i := ⟨_, (Sp.pt_toRingHom z).symm⟩
  have hx : IsMax (x.map i).support := by
    change IsMax (x.hom.pt (Sp.pt i)).support
    rwa [Scheme.pt.support_pt, ← Order.coheight_eq_zero, coheight_map, Order.coheight_eq_zero]
  exact ((ha.map i).deck_max C h g hx).unique (hy.map i)

/-- Deck law on the overlap. -/
lemma On.deck {x : B.X.pt R} {α} (hu : IsUnit (C.aux.n : R)) (ha : B.On x α) :
    C.On ((B.deck C h g).pt x) (act h g α) := by
  obtain ⟨y,rfl,⟨e⟩⟩ := ha
  let T := Localization.Away (C.aux.n : B.D.A)
  let z := Sp.pt (algebraMap B.D.A T)
  have : IsOpenImmersion z.hom := IsOpenImmersion.of_isLocalization (C.aux.n : B.D.A)
  have : IsOpenImmersion (B.inc.pt z).hom := by
    change IsOpenImmersion (z.hom ≫ B.inc)
    infer_instance
  have ht : IsUnit (C.aux.n : T) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := T) (C.aux.n : B.D.A)
  let i : T →+* R := IsLocalization.Away.lift (C.aux.n : B.D.A) (g := y.toRingHom) (by simpa)
  have hi : z.map i = y :=
    Sp.ptEquiv.injective (by
      change (z.map i).toRingHom = y.toRingHom
      rw [Sp.toRingHom_map, Sp.toRingHom_pt]
      exact RingHom.ext (fun a => IsLocalization.Away.lift_eq (hg := by simpa) ..))
  have hd := ((B.on_mark z).deck_open C h g ht).map i
  rw [← Scheme.pt.pt_map, ← Scheme.pt.pt_map, hi] at hd
  rw [← hi, B.D.mark_map] at e
  exact hd.iso (actIso h g e)

variable (B)

lemma deck_self : C.deck C le_rfl 1 = 𝟙 _ := by
  apply ext_gen C.j
  intro K _ x hx
  obtain ⟨_,ha⟩ := exists_on_gen hx
  have := ha.deck_max C le_rfl 1 hx
  rw [act_one] at this
  exact this.unique ha

lemma deck_comp (D' : Compact l) (k : l ≤ m) (g' : GLMark l) :
    B.deck C h g ≫ C.deck D' k g' = B.deck D' (k.trans h) (GLMark.red k g * g') := by
  apply ext_gen B.j
  intro K _ x hx
  obtain ⟨_,ha⟩ := exists_on_gen hx
  have := (ha.deck_max C h g hx).deck_max D' k g' (deck_max C h g hx)
  rw [act_act] at this
  exact this.unique (ha.deck_max D' _ _ hx)

end

/-! ## Moduli interpretation independent of chosen chart -/

variable [Surface.Theory]

abbrev switch (C C' : Compact m) : C.X ⟶ C'.X := C.deck C' le_rfl 1

lemma switch_comp (C C' C'' : Compact m) :
    C.switch C' ≫ C'.switch C'' = C.switch C'' := by simp [switch, deck_comp]

lemma switch_back (C C' : Compact m) :
    C.switch C' ≫ C'.switch C = 𝟙 _ :=
  (switch_comp _ _ _).trans C.deck_self

instance (C C' : Compact m) : IsIso (C.switch C') :=
  ⟨⟨C'.switch C, switch_back .., switch_back ..⟩⟩

def Models (C : Compact m) (x : C.X.pt R) (α : Mark m R) : Prop :=
  ∃ D' : Compact m, D'.On ((C.switch D').pt x) α

variable {x y : C.X.pt R} {α β : Mark m R}

lemma On.models (h : C.On x α) : C.Models x α :=
  ⟨C, by rw [switch, deck_self]; exact h⟩

namespace Models

lemma chart_on (h : C.Models x α) (C' : Compact m) (hu : IsUnit (C'.aux.n : R)) :
    C'.On ((C.switch C').pt x) α := by
  obtain ⟨D',h⟩ := h
  rw [← C.switch_comp D', Scheme.pt.pt_comp, ← act_one α]
  exact h.deck C' _ _ hu

lemma on (h : C.Models x α) (hu : IsUnit (C.aux.n : R)) : C.On x α := by
  have := h.chart_on C hu
  rw [Compact.switch, deck_self] at this
  exact this

lemma adm (h : C.Models x α) : α.Admissible :=
  let ⟨_,h⟩ := h; h.adm

lemma good (h : C.Models x α) : m.Good R :=
  let ⟨D',h⟩ := h; D'.chart.good h.unit

lemma eq_j (h : C.Models x α) : C.j.pt x = POne.fin α.E.j := by
  obtain ⟨D',h⟩ := h
  rw [← C.deck_j D' le_rfl 1, Scheme.pt.pt_comp]
  exact h.eq_j

lemma map (h : C.Models x α) (i : R →+* S) : C.Models (x.map i) (α.map i) :=
  let ⟨D',h⟩ := h; ⟨D', by rw [Scheme.pt.pt_map]; exact h.map i⟩

lemma unique (h : C.Models x α) (h' : C.Models y α) : x = y :=
  let ⟨D',h⟩ := h; (C.switch D').pt_injective (h.unique (h'.chart_on _ h.unit))

lemma iso (h : C.Models x α) (e : α.Iso β) : C.Models x β :=
  let ⟨_,h⟩ := h; ⟨_,h.iso e⟩

lemma iso_nonempty (h : C.Models x α) (h' : C.Models x β) : Nonempty (α.Iso β) :=
  let ⟨_,h⟩ := h; h.iso_nonempty (h'.chart_on _ h.unit)

lemma iso_eq (h : C.Models x α) (e e' : α.Iso β) : e = e' :=
  let ⟨D',h⟩ := h
  Chart.unique_iso (c := D'.chart) h.unit h.adm e e'

lemma iso_unique (h : C.Models x α) (h' : C.Models x β) : Nonempty (Unique (α.Iso β)) :=
  let ⟨e⟩ := h.iso_nonempty h'
  ⟨⟨⟨e⟩, fun f => h.iso_eq f e⟩⟩

lemma deck [EC.LiftTheory] (h : C.Models x α) (B : Compact l)
    (k : l ≤ m) (g : GLMark l) (hl : l.Good R) :
    B.Models ((C.deck B k g).pt x) (act k g α) := by
  obtain ⟨D',h⟩ := h
  obtain ⟨B',hu⟩ := exists_good hl
  have := h.deck B' k g hu
  rw [← Scheme.pt.pt_comp,switch,deck_comp,map_one,one_mul] at this
  exact ⟨B', by rw [← Scheme.pt.pt_comp,switch,deck_comp,GLMark.red_refl,mul_one]; exact this⟩

end Models

section
variable [EC.LiftTheory]

lemma exists_mark (h : m.Good R) {a} (hx : C.j.pt x = POne.fin a) :
    ∃ α, C.Models x α := by
  obtain ⟨D',hu⟩ := exists_good h
  obtain ⟨α,hα⟩ := D'.exists_on_mark hu (x := (C.switch D').pt x)
    (a := a) (by rwa [← Scheme.pt.pt_comp,switch,deck_j])
  exact ⟨α,D',hα⟩

variable (C)

lemma of_adm (h : m.Good R) (ha : α.Admissible) : ∃ x, C.Models x α := by
  obtain ⟨D',hu⟩ := exists_good h
  obtain ⟨x,hx⟩ := D'.exists_on hu ha
  exact ⟨(D'.switch C).pt x,D', by rw [← Scheme.pt.pt_comp,switch_back]; exact hx⟩

lemma of_full (hu : IsUnit ((m:ℕ):R)) (ha : α.Full) : ∃ x, C.Models x α :=
  C.of_adm (Lvl.good_of_unit hu) (ha.admissible hu)

lemma of_onto [IsAlgClosed K] (h : m.Good K) {α : Mark m K} (ha : α.Onto) :
    ∃ x, C.Models x α :=
  let ⟨D',hu⟩ := exists_good h
  C.of_adm h (Chart.Interior.admit_onto (c := D'.chart) hu ha)

end

/-! ## Surjectivity of deck maps

Over algebraically closed fields of characteristic zero, full markings
always lift to higher level by GL transitivity. -/

variable (B : Compact n) (h : m ≤ n) (g : GLMark m)

lemma gen_lift [IsAlgClosed K] {x : C.X.pt K} (hx : IsMax x.support) :
    ∃ y, (B.deck C h g).pt y = x := by
  have := charZero hx
  obtain ⟨α,hα⟩ := exists_on_gen hx
  have un : IsUnit ((n:ℕ):K) := (Nat.cast_ne_zero.mpr n.ne).isUnit
  obtain ⟨β,he,hf⟩ := Mark.exists_full_tf un α.E
  have ha := hf.admissible un
  have d := Lvl.dvd_iff_le.mpr h
  obtain ⟨k,hk⟩ := (ha.restrict d).onto.exists_change hα.adm.onto he
  obtain ⟨t,ht⟩ := Vec.GL_surjective d (k * g⁻¹)
  obtain ⟨y,hy⟩ := B.exists_on B.aux_unit (ha.change t)
  have := hy.deck C h g C.aux_unit
  rw [act,Mark.restrict_change,ht,Mark.change_change,inv_mul_cancel_right,hk] at this
  exact ⟨y,this.unique hα⟩

variable (C)

instance : IsFinite (B.deck C h g) := by
  have : IsFinite (B.deck C h g ≫ C.j) := by rw [deck_j]; infer_instance
  exact .of_comp _ C.j

instance : Surjective (B.deck C h g) := by
  constructor
  intro z
  obtain ⟨x,hx,hs⟩ := max_gen C.j z
  refine hs.mem_closed (B.deck C h g).isClosedMap.isClosed_range ?_
  let L := AlgebraicClosure (C.X.residueField x)
  let a : C.X.pt L := (C.X.ptRes x).map (algebraMap _ _)
  have he : a.support = x := (Scheme.pt.support_map ..).trans (Scheme.pt.support_ptRes _)
  obtain ⟨y,hy⟩ := gen_lift B h g (x := a) (by rwa [he])
  exact ⟨y.support, by rw [← Scheme.pt.support_pt,hy,he]⟩

end Compact

/-! ## Volume

Generic Weil pairing, extended over the compactification by normality.
-/

namespace W

open scoped Matrix

variable {a b : ℕ}

def tor (α : Mark a K) : Vec a →ₗ[ZMod a] α.E.torsion a :=
  AddMonoidHom.toZModLinearMap a (α.mark.codRestrict _ α.killed)

def val (α : Mark a K) : Kˣ :=
  α.E.weil a (α.mark (Vec.e 0)) (α.mark (Vec.e 1))

variable [CharZero K]

lemma restrict [EC.LevelWeilTheory] (d : b ∣ a) (α : Mark a K) (ha : a ≠ 0) :
    val (α.restrict d) = val α ^ (a / b) := by
  unfold val
  rw [Mark.restrict_mark, Mark.restrict_mark, Vec.inc_e, Vec.inc_e,
    map_nsmul,map_nsmul]
  change α.E.weil b _ _ = _
  generalize he : a / b = c
  have hm : a = c * b := he ▸ (Nat.div_mul_cancel d).symm
  subst a
  exact EC.LevelWeilTheory.lower α.E c b ha (tor α _) (tor α _)

variable [EC.WeilTheory] [NeZero a] (α : Mark a K)

lemma law : α.E.WeilLaw a :=
  EC.WeilTheory.law α.E (Nat.cast_ne_zero.mpr (NeZero.ne a))

lemma iso {β : Mark a K} (e : α.Iso β) : val α = val β := by
  rw [val,val, ← e.pt_mark, ← e.pt_mark]
  exact ((law α).iso e.iso (tor α _) (tor α _)).symm

lemma map {L : Type} [Field L] (i : K →+* L) :
    (val (α.map i)).val = i (val α).val :=
  congrArg Units.val ((law α).map (tor α _) (tor α _) i)

lemma change (g : GL (Fin 2) (ZMod a)) :
    val (α.change g) = val α ^ g.det.val.val := by
  have hh (i) : tor α (g.val *ᵥ Vec.e i) =
      g.val 0 i • tor α (Vec.e 0) + g.val 1 i • tor α (Vec.e 1) := by
    rw [← Vec.decomp (g.val *ᵥ Vec.e i), map_add, map_smul, map_smul]
    simp [Vec.e]
  change EC.wei (tor α (g.val *ᵥ Vec.e 0)) (tor α (g.val *ᵥ Vec.e 1)) =
    val α ^ g.val.det.val
  rw [hh, hh, (law α).det_pow, ← Matrix.det_fin_two]
  rfl

lemma primitive (ha : α.Admissible) : IsPrimitiveRoot (val α) a := by
  have hu : IsUnit (a : K) := (Nat.cast_ne_zero.mpr (NeZero.ne _)).isUnit
  have hb : Function.Bijective (tor α) :=
    ⟨fun _ _ h => (ha.full hu).injective (congrArg Subtype.val h),
      fun P => let ⟨v,hv⟩ := ha.onto P.val P.prop; ⟨v,Subtype.ext hv⟩⟩
  have := (law α).primitive ((Pi.basisFun _ _).map (LinearEquiv.ofBijective _ hb))
  simp only [Module.Basis.map_apply, Pi.basisFun_apply] at this
  exact this

lemma exists_vol (ha : α.Admissible) :
    ∃ z : Vol a K, z.val = (val α).val :=
  ⟨⟨_, (IsPrimitiveRoot.coe_units_iff.mpr (primitive α ha)).isRoot_cyclotomic
    (NeZero.pos a)⟩,rfl⟩

end W

namespace Compact

variable [Surface.Theory] [EC.WeilTheory] (C : Compact m)

lemma exists_volume : ∃ f : C.X ⟶ Sp (Cyclo m),
    ∀ {K : Type} [Field K] {x : C.X.pt K} {α}, IsMax x.support → C.Models x α →
      (Vol.ofPt (f.pt x)).val = (W.val α).val := by
  have aux (x : C.X) (hx : IsMax x) :
      ∃ z : Vol m (C.X.residueField x), ∃ α, C.Models (C.X.ptRes x) α ∧
        z.val = (W.val α).val := by
    have he : IsMax (C.X.ptRes x).support := by rwa [Scheme.pt.support_ptRes]
    have := charZero he
    obtain ⟨α,ha⟩ := exists_on_gen he
    obtain ⟨z,hz⟩ := W.exists_vol α ha.adm
    exact ⟨_,_,ha.models,hz⟩
  choose z β hb hz using aux
  obtain ⟨f,_,hf⟩ := Surface.Theory.lift C.normal (toZ _) (toZ _)
    (fun x hx => (z x hx).pt) (by intros; exact Scheme.pt.ext (Subsingleton.elim ..))
  refine ⟨f,?_⟩
  intro K _ x α hx ha
  have := charZero hx
  have := charZero (x := C.X.ptRes x.support) (by rwa [Scheme.pt.support_ptRes])
  have h := (hb _ hx).map x.evalRes
  rw [Scheme.pt.ptRes_map_evalRes] at h
  obtain ⟨e⟩ := ha.iso_nonempty h
  rw [← x.ptRes_map_evalRes, Scheme.pt.pt_map, hf _ hx, Vol.ofPt_map,
    Vol.ofPt_pt, Vol.val_map, hz, W.iso _ e, W.map]

def volume : C.X ⟶ Sp (Cyclo m) := C.exists_volume.choose

lemma vol_gen {x : C.X.pt K} {α} (hx : IsMax x.support) (ha : C.Models x α) :
    (Vol.ofPt (C.volume.pt x)).val = (W.val α).val :=
  C.exists_volume.choose_spec hx ha

lemma deck_volume [EC.LevelWeilTheory] (B : Compact n) (h : m ≤ n) (g : GLMark m) :
    B.deck C h g ≫ C.volume = B.volume ≫ Vol.power h g.det := by
  apply ext_gen B.j
  intro K _ x hx
  have := charZero hx
  obtain ⟨α,ha⟩ := exists_on_gen hx
  refine Vol.ofPt_injective (Vol.ext ?_)
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp,
    C.vol_gen (deck_max C h g hx) (ha.deck_max C h g hx).models, Vol.ofPt_power,
    Vol.val_smul,Vol.val_reduce,B.vol_gen hx ha.models,act,W.change,W.restrict _ α n.ne,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]

end Compact
end OAI.NumberTheory.Transcendence.Modularity.LLC.ModelProof
