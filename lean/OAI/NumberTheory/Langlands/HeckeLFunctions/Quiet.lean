module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Horizontal
public import OAI.NumberTheory.Langlands.Hyper.Pinned

/-!
# Cycle classes with supports
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Langlands OAI.LinearAlgebra.Langlands

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

namespace LeafTrial

section
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
  {L : Type} [AddCommGroup L] [Module ℝ L]
  (E : Extension D P) (s : L →ₗ[ℝ] E.GL) (K : VSub E.D)

def widen : Trial.Map (.id ℝ) ((E.reduce K).trial s) (E.trial s) where
  kern := (Sites.asHom (E.reduceIncl K).onA.hom).semi
  mid := (Sites.asHom ((E.reduceIncl K).onL (E := E.reduce K) s s .id (fun _ => rfl)).hom).semi
  lab := .id
  incl _ _ := rfl
  proj _ _ := rfl

end

section

variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

abbrev raw (l : U.Leaf V) : Trial ℝ D.Test (PSquare ℝ V × P) :=
  U.ext.trial l.label

lemma raw_good (r : l.Ready X) : (raw l).Good D.J :=
  U.ext.trial_good l.label r.has

lemma raw_boundary (r : l.Ready X) (x) : (raw_good r).boundary x = r.boundary x :=
  Extension.trial_boundary r.has x

def bare (l : U.Leaf V) : Trial.Map (.id ℝ) l.trial (raw l) :=
  widen U.ext l.label U.star

end

end LeafTrial

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported

variable (A) {U V : Off (A.D P).Test}

/-- Unreduced trial. -/
def raw (P : Permission G.Z) : Trial ℝ (A.D P).Test (H.Labels G.Pt P) :=
  LeafTrial.raw (A.leaf P)

lemma raw_good (P) : (A.raw P).Good (A.D P).J :=
  LeafTrial.raw_good (A.ready P)

lemma raw_boundary (x) :
    (A.raw_good P).boundary x = (A.ready P).boundary x :=
  LeafTrial.raw_boundary (A.ready P) x

def bare (P) : Trial.Map (.id ℝ) (A.trial P) (A.raw P) :=
  LeafTrial.bare (A.leaf P)

/-- Sign convention in real labels. -/
def chReal (G : Ground) (H : Harmonic G.K) (P : Permission G.Z) :
    P.Dvs G.Pt →ₗ[ℝ] H.Labels G.Pt P :=
  - (show P.Dvs G.Pt →ₗ[ℝ] H.Labels G.Pt P from LinearMap.inr ..)

/-- Volume (tropical coordinate). -/
def volume (X : (A.D P).Test) : (A.raw P).M.obj X →ₗ[ℝ] VAt (A.U P).ds X where
  toFun y := y.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pin (P) : (A.raw_good P).extn.Pin where
  sub X := LinearMap.ker (A.volume X)
  res {X Y} u y hy := show resm _ u (A.volume Y y) = 0 from by
    rw [LinearMap.mem_ker.mp hy,map_zero]
  apart _ _ h := Subtype.ext h

/-- Profiles having a lift with tropical coordinate zero. -/
def mute (X : (A.D P).Test) : Submodule ℝ (P.Dvs G.Pt) where
  carrier := {p | (A.U P).ext.Lifted (Y := X) 0 p 0}
  zero_mem' := .zero ..
  add_mem' hx hy := by simpa only [add_zero] using! Extension.Lifted.add hx hy
  smul_mem' c _ hx := by simpa only [smul_zero] using! Extension.Lifted.smul c hx

lemma mute_lift (X : (A.D P).Test) {p} (hp : p ∈ A.mute X) :
    ∃ y ∈ (A.pin P).sub X, (A.raw P).p X y = chReal G H P p := by
  have t : ((A.leaf P).tensor 0).app X = 0 := by rw [map_zero]; rfl
  let y : (A.raw P).M.obj X := ⟨((0,p),0), by
    change (A.U P).ext.Lifted (((A.leaf P).tensor 0).app X) p 0
    rw [t]
    exact hp⟩
  exact ⟨-y, Submodule.neg_mem _ (show y.val.2 = 0 from rfl), rfl⟩

variable (U)

/-- Profiles quiet over U. -/
def quiet : Submodule ℝ (P.Dvs G.Pt) where
  carrier := {p | ∀ X, U.ok X → p ∈ A.mute X}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' hr hs _ h := Submodule.add_mem _ (hr _ h) (hs _ h)
  smul_mem' _ _ hr _ h := Submodule.smul_mem _ _ (hr _ h)

lemma quiet_pin (p : A.quiet U) :
    (A.pin P).Quiet U (chReal G H P p.val) :=
  fun X hx => A.mute_lift X (p.prop X hx)

/-- Relative cycle class with the lift through the negative profile,
tropical coordinate zero over U. -/
def soft : A.quiet U →ₗ[ℝ] RelOne (A.D P).J U (A.raw P).A :=
  (A.pin P).linear (M := A.quiet U) (chReal G H P ∘ₗ (A.quiet U).subtype) (A.quiet_pin U)

lemma ch_boundary (p) :
    (A.raw_good P).boundary (chReal G H P p) = (A.ready P).cycle p :=
  (A.raw_boundary _).trans (map_neg (A.ready P).boundary (0,p))

lemma abs_soft (p) :
    ExtOne.pre U.abs (A.soft U p) = (A.ready P).cycle p.val :=
  ((A.pin P).cycle_abs (A.quiet_pin U p)).trans (A.ch_boundary _)

abbrev quietC := Trial.complexSub (L := P.Dvs G.Pt) (A.quiet U)

lemma quiet_pinC (p : A.quietC U) :
    (A.pin P).complex.Quiet U (H.chLabel G.Pt P p.val) :=
  (A.pin P).quiet_complex (A.quiet_pin U ⟨_,p.prop.1⟩) (A.quiet_pin U ⟨_,p.prop.2⟩)

def softC : A.quietC U →ₗ[ℂ] RelOne (A.D P).J U (A.raw P).complex.A :=
  (A.pin P).complex.linear (M := A.quietC U)
    (H.chLabel G.Pt P ∘ₗ (A.quietC U).subtype) (A.quiet_pinC U)

lemma abs_softC (p) :
    ExtOne.pre U.abs (A.softC U p) = (A.raw_good P).complex.boundary (H.chLabel G.Pt P p.val) :=
  (A.pin P).complex.cycle_abs (A.quiet_pinC U p)

lemma complex_soft (p : A.quiet U) :
    ExtOne.complex (U.change _) (A.soft U p) =
      A.softC U ⟨Complexif.incl p.val, show _ ∧ _ from ⟨p.prop,(A.quiet U).zero_mem⟩⟩ := by
  refine (A.pin P).complex_cycle ?_ (A.quiet_pin U p)
    (A.quiet_pinC U ⟨Complexif.incl p.val, ⟨p.prop,(A.quiet U).zero_mem⟩⟩)
  apply Complexif.ext
  · rfl
  · exact (map_zero (chReal G H P)).symm

variable {U}

lemma quiet_mono (h : U ≤ V) : A.quiet V ≤ A.quiet U :=
  fun _ hp _ hx => hp _ (h hx)

lemma soft_mono (h : U ≤ V) (p : A.quiet V) :
    ExtOne.pre (Off.widen h) (A.soft V p) = A.soft U ⟨_,A.quiet_mono h p.prop⟩ :=
  (A.pin P).cycle_mono h (A.quiet_pin V p) (A.quiet_pin U ⟨_,A.quiet_mono h p.prop⟩)

lemma quietC_mono (h : U ≤ V) : A.quietC V ≤ A.quietC U :=
  fun _ hp => ⟨A.quiet_mono h hp.1,A.quiet_mono h hp.2⟩

lemma softC_mono (h : U ≤ V) (p : A.quietC V) :
    ExtOne.pre (Off.widen h) (A.softC V p) = A.softC U ⟨_,A.quietC_mono h p.prop⟩ :=
  (A.pin P).complex.cycle_mono h (A.quiet_pinC V p) (A.quiet_pinC U ⟨_,A.quietC_mono h p.prop⟩)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album

/-! ## Supports -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

open Hyper

namespace Transports

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  {U' : Setup D' P'} {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {l' : U'.Leaf V'} {X' : D'.Test}
  {c : U.Compare U' F φ} {g : V →L[ℝ] V'}
  [IsSite D] [IsSite D'] [U.Good] [U'.Good] [HaveOmega k]

variable (h : l.Transports l' c g) (r : l.Ready X) (r' : l'.Ready X')

def high : VMor F (U.ext.L l.label) (U'.ext.L l'.label) :=
  c.cmp.onL (E := U.ext) l.label l'.label ((PSquare.map g).toLinearMap.prodMap φ)
    (fun _ => Prod.ext (h.tensor r r' _).symm rfl)

end Transports

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported

variable (A)
  {U : Off (A.D P).Test} {V : Off (A.D Q).Test}

lemma mute_res {X Y : (A.D P).Test} (u : X ⟶ Y) : A.mute Y ≤ A.mute X := by
  intro p hp
  change (A.U P).ext.Lifted (Y := Y) 0 p 0 at hp
  have h := hp.res u
  rw [map_zero,map_zero] at h
  exact h

variable [HaveOmega k]

lemma mute_move (f : P ⟶ Q) (X) {p} (hp : p ∈ A.mute ((A.shift f).obj X)) :
    G.divPull f p ∈ A.mute X := by
  change (A.U Q).ext.Lifted (Y := (A.shift f).obj X) 0 p 0 at hp
  have h := (A.move f).cmp.lifted hp
  rw [map_zero,map_zero] at h
  exact h

lemma quiet_move (f : P ⟶ Q) (u : U ≤ V.pull (A.shift f).functor)
    {p} (hp : p ∈ A.quiet V) : G.divPull f p ∈ A.quiet U :=
  fun X hx => A.mute_move f X (hp _ (u hx))

lemma quietC_move (f : P ⟶ Q) (u : U ≤ V.pull (A.shift f).functor)
    {p} (hp : p ∈ A.quietC V) : Complexif.map (G.divPull f) p ∈ A.quietC U :=
  ⟨A.quiet_move f u hp.1,A.quiet_move f u hp.2⟩

variable [G.DivPull]

def loud : A.Chord (fun P => (A.raw P).M) :=
  Chord.sub A.ambient (fun P => (A.U P).ext.lsub (A.leaf P).label) fun {P Q} f X x hx => by
    let c := (A.transport f).high (A.ready Q) (A.ready P)
    change (relabel G H _ x.1,A.ds.map (.across f X) x.2) ∈ _
    rw [A.ds_across]
    exact (c.app X ⟨x,hx⟩).prop

variable {A} {X : (A.D P).Test} {Y : (A.D Q).Test}

lemma loud_i (i : A.Hop X Y) (x) :
    A.loud.map i ((A.raw Q).i.app Y x) = (A.raw P).i.app X (A.ker.map i x) :=
  Subtype.ext (Prod.ext (map_zero (relabel G H i.f)) rfl)

lemma loud_pin (i : A.Hop X Y) {x} (hx : x ∈ (A.pin Q).sub Y) :
    A.loud.map i x ∈ (A.pin P).sub X := by
  change A.volume Y x = 0 at hx
  change A.ds.map i (A.volume Y x) = 0
  rw [hx,map_zero]

variable (A)

def rawMap (f : P ⟶ Q) :
    Trial.Map (.id ℝ) ((A.raw Q).pull (A.shift f).functor) (A.raw P) where
  kern := (A.ker.shift f).semi
  mid := (A.loud.shift f).semi
  lab := relabel G H f
  incl X := loud_i (.across f X)
  proj _ _ := rfl

lemma soft_move (f : P ⟶ Q) (u : U ≤ V.pull (A.shift f).functor) (p : A.quiet V) :
    ExtOne.post (A.rawMap f).kern.cycle
      (ExtOne.pre (Off.widen u) (ExtOne.restrict (A.shift f).lifts (A.soft V p))) =
        A.soft U ⟨_,A.quiet_move f u p.prop⟩ := by
  refine (A.pin Q).across (A.pin P) (A.shift f).lifts (A.rawMap f)
    (fun X _ => loud_pin (.across f X)) u ?_ (A.quiet_pin V p)
      (A.quiet_pin U ⟨_,A.quiet_move f u p.prop⟩)
  exact congrArg Complexif.re (rename_ch (H := H) f (Complexif.incl p.val))

def loudC : A.Chord (fun P => (A.raw P).complex.M) := A.loud.complex

def kerC : A.Chord (fun P => (A.raw P).complex.A) := A.ker.complex

def rawMapC (f : P ⟶ Q) :
    Trial.Map (.id ℂ) ((A.raw Q).complex.pull (A.shift f).functor) (A.raw P).complex :=
  (A.rawMap f).complex

variable {A} in
lemma loud_pinC (i : A.Hop X Y) {x} (hx : x ∈ (A.pin Q).complex.sub Y) :
    A.loudC.map i x ∈ (A.pin P).complex.sub X :=
  ⟨loud_pin i hx.1, loud_pin i hx.2⟩

lemma softC_move (f : P ⟶ Q) (u : U ≤ V.pull (A.shift f).functor) (p : A.quietC V) :
    ExtOne.post (A.rawMapC f).kern.cycle
      (ExtOne.pre (Off.widen u) (ExtOne.restrict (A.shift f).lifts (A.softC V p))) =
        A.softC U ⟨_,A.quietC_move f u p.prop⟩ :=
  (A.pin Q).complex.across (A.pin P).complex (A.shift f).lifts (A.rawMapC f)
    (fun X _ => loud_pinC (.across f X)) u (rename_ch f p.val) (A.quiet_pinC V p)
      (A.quiet_pinC U ⟨_,A.quietC_move f u p.prop⟩)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album

/-! ## Absolute injection from reduced coefficients (complex) -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ}

def bareC (A : Album k G H) (P) :
    Trial.Map (.id ℂ) (A.trial P).complex (A.raw P).complex :=
  (A.bare P).complex

variable (p : A.Powers d₀)

include p

lemma Powers.bare_injective (P) :
    Function.Injective (ExtOne.post (J := (A.D P).J) (L := scalars ℝ _) (A.bare P).kern.cycle) :=
  (p.sound P).coeff

lemma Powers.bareC_injective (P) :
    Function.Injective
      (ExtOne.post (J := (A.D P).J) (L := scalars ℂ _) (A.bareC P).kern.cycle) :=
  ExtOne.post_complex_injective (atScalars _) _ (p.bare_injective P)

lemma Powers.bareC_boundary (l) :
    ExtOne.post (A.bareC P).kern.cycle
      ((Trial.Good.complex (T := A.trial P) (p.sound P).good).boundary l) =
        (A.raw_good P).complex.boundary l := by
  let g := Trial.Good.complex (T := A.trial P) (p.sound P).good
  refine Eq.trans ?_ ((A.bareC P).boundary g (A.raw_good P).complex l)
  exact Subtype.ext (Hyper.H.semi_eq_post (atScalars _) (A.bareC P).kern
    (fun _ _ => rfl) (g.boundary l).val).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album

/-! ## Contrast: the col:places example -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ}
variable {U V : Off (A.D P).Test} (p : A.Powers d₀)

/-- Reduced connecting class ∂(0,h). -/
def short (h : P.Dvs G.Pt) :
    HOne (A.D P).J ((A.leaf P).trial.A) :=
  (p.sound P).good.boundary (0,h)

/-- Unreduced connecting class ∂(0,h). -/
def long (A : Album k G H) (h : P.Dvs G.Pt) :
    HOne (A.D P).J (A.raw P).A :=
  (A.ready P).boundary (0,h)

lemma long_of_short (h : P.Dvs G.Pt) :
    (A.U P).ext.H1incl (A.U P).star (short p h) = A.long h :=
  (p.sound P).incl _

lemma long_rel (x : A.quiet U) : ExtOne.pre U.abs (-A.soft U x) = A.long x.val :=
  (map_neg _ _).trans (by
    rw [A.abs_soft]
    exact neg_neg _)

lemma long_product (h : Off.Cover (A.D P).J U V)
    {x y} (hx : x ∈ A.quiet U) (hy : y ∈ A.quiet V) :
    Hyper.H.tensor (A.long x).val (A.long y).val = 0 ∧
      (A.raw P).A.put (A.long x) * (A.raw P).A.put (A.long y) = 0 := by
  have a := long_rel (⟨x,hx⟩ : A.quiet U)
  have b := long_rel (⟨y,hy⟩ : A.quiet V)
  rw [show A.long x = _ from a.symm, show A.long y = _ from b.symm]
  constructor
  · exact Hyper.H.disjoint h _ _
  · change (RingH.ofH (Hyper.H.post (A.raw P).A.wedgeGen (ExtOne.pre _ _).val) :
      RingH (A.D P).J (A.raw P).A.wedge) *
      RingH.ofH (Hyper.H.post _ (ExtOne.pre _ _).val) = 0
    rw [ExtOne.val_pre,ExtOne.val_pre,← Hyper.H.pre_post, ← Hyper.H.pre_post]
    exact Hyper.H.mul_disjoint h _ _

include p in
lemma short_mag {i : Fin P.n} {f} (hd : d₀ f ≠ 0) :
    (0,P.unary G.Pt i f) ∉ (A.leaf P).domain := by
  rw [(p.sound P).domain,map_zero,wtP_unary]
  intro he
  apply hd
  simpa [Weight.unary_fst] using congrArg (fun w => w.1 i) he.symm

lemma short_product [SplitResult] (i j : Fin P.n) {f g} (hf : d₀ f ≠ 0) (hg : d₀ g ≠ 0) :
    (A.leaf P).trial.A.put (short p (P.unary G.Pt i f)) *
      (A.leaf P).trial.A.put (short p (P.unary G.Pt j g)) ≠ 0 :=
  (p.harvest P).real.mul_ne (short_mag p hf) (short_mag p hg)

/-- col:places, col:polynomial contrast. -/
structure Contrast (x y : P.Dvs G.Pt) : Prop where
  short_mul :
    (A.leaf P).trial.A.put (short p x) * (A.leaf P).trial.A.put (short p y) ≠ 0
  long_tensor : Hyper.H.tensor (A.long x).val (A.long y).val = 0
  long_mul : (A.raw P).A.put (A.long x) * (A.raw P).A.put (A.long y) = 0

lemma contrast [SplitResult] (h : Off.Cover (A.D P).J U V)
    (i j : Fin P.n) {f g} (hf : d₀ f ≠ 0) (hg : d₀ g ≠ 0)
    (hx : P.unary G.Pt i f ∈ A.quiet U)
    (hy : P.unary G.Pt j g ∈ A.quiet V) :
    Contrast p (P.unary G.Pt i f) (P.unary G.Pt j g) :=
  let l := long_product h hx hy
  ⟨short_product p i j hf hg,l.1,l.2⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
