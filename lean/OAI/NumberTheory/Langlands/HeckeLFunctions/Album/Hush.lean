module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.DeckMark
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Quiet

/-!
# Pinned lifts with twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (E : Twist Γ)

namespace Trio

structure Pins (t : A.Trio) where
  atPin (P : _) : (t.e P).Pin
  move {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y)
    {x} : x ∈ (atPin Q).sub Y → t.m.map j x ∈ (atPin P).sub X

namespace Pins

variable {t : A.Trio} (c : t.Pins)

/-- Pin componentwise. -/
def down : (t.downE r E).Pin where
  sub X :=
    let W := (c.atPin P).sub (r.up X)
    { carrier := {x | ∀ l, x l ∈ W}
      zero_mem' _ := W.zero_mem
      add_mem' hx hy l := W.add_mem (hx l) (hy l)
      smul_mem' _ _ hx l := W.smul_mem _ (hx l) }
  res u _ hx _ := c.move (r.hop u) (hx _)
  apart _ _ hx := LinearMap.ext fun l => (c.atPin P).apart _ _ (hx l)

lemma test (X) (x : TwistBy E ((t.lab P).obj (r.up X)))
    (hx : ∀ l, x l ∈ (c.atPin P).image.sub (r.up X)) :
    x ∈ (c.down r E).image.sub X := by
  let W := (c.atPin P).sub (r.up X)
  let p := (t.e P).p.app (r.up X)
  let f := p ∘ₗ W.subtype
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict
  let z := x.codRestrict (LinearMap.range f) (fun l => by
    obtain ⟨y,hy,h⟩ := hx l
    exact ⟨⟨y,hy⟩,h⟩)
  refine ⟨W.subtype ∘ₗ g ∘ₗ z, fun l => (g (z l)).prop, LinearMap.ext fun l => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (z l))

lemma slice (l)
    {v : (scalars _ _).Hom (r.deck.tags.sys E (r.sys t.h))}
    {v' : (scalars _ _).Hom (t.lab P)}
    {U} (h : (c.down r E).Has U v) (h' : (c.atPin P).Has (U.pull r.incl.functor) v')
    (e : ∀ X x, v.app (r.incl.obj X) x l = v'.app X x) :
    ExtOne.post (Place.eval r E t.l l)
      (ExtOne.restrict r.incl.lifts ((c.down r E).boundary h)) =
        (c.atPin P).boundary h' := by
  rw [Extn.Pin.restrict]
  exact Extn.Pin.natural ((c.down r E).pull r.incl.lifts) (c.atPin P) (Place.eval r E t.l l)
    (Place.eval r E t.m l) (Place.eval r E t.h l)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ hx => hx l) (h.pull r.incl.lifts) h' (fun X => e X _)

variable {r s E} {F : Twist Δ} {b : r.Step s} {u : F →L[ℂ] E}

lemma transport (a : b.Allow u)
    {v : (scalars _ _).Hom (s.deck.tags.sys F (s.sys t.h))}
    {v' : (scalars _ _).Hom (r.deck.tags.sys E (r.sys t.h))}
    {U V} (h : (c.down s F).Has U v) (h' : (c.down r E).Has V v')
    (i : V ≤ U.pull b.F.functor)
    (e : ∀ X x l, t.h.map (b.along X) (v.app (b.F.obj X) x (l.comp u)) = v'.app X x l) :
    ExtOne.post (a.fits.hom (b.onSys t.l))
      (ExtOne.pre (Off.widen i) (ExtOne.restrict b.F.lifts ((c.down s F).boundary h))) =
        (c.down r E).boundary h' := by
  erw [(c.down s F).restrict b.F.lifts h,
    ((c.down s F).pull b.F.lifts).boundary_mono i (h.pull b.F.lifts)]
  exact Extn.Pin.natural ((c.down s F).pull b.F.lifts) (c.down r E) (a.fits.hom (b.onSys t.l))
    (a.fits.hom (b.onSys t.m)) (a.fits.hom (b.onSys t.h))
    (fun X _ => LinearMap.ext fun _ => t.inj (b.along X) _)
    (fun X _ => LinearMap.ext fun _ => t.π (b.along X) _)
    (fun X _ hx _ => c.move (b.along X) (hx _)) _ _ (fun X => LinearMap.ext (e X _))

end Pins

end Trio

/-! ## Comparing extensions -/

namespace Chord

variable {L M : (P : _) → Sys ℂ (A.D P).Test}

structure Link (c : A.Chord L) (d : A.Chord M) where
  f (P : _) : (L P).Hom (M P)
  commute {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) (x) :
    d.map j ((f Q).app Y x) = (f P).app X (c.map j x)

namespace Link

def id (c : A.Chord L) : Link c c := ⟨fun _ => .id _, fun _ _ => rfl⟩

variable {c : A.Chord L} {d : A.Chord M} (u : Link c d)

def down : (r.sys c).Hom (r.sys d) :=
  .mk (fun X => (u.f P).app (r.up X)) (fun v => u.commute (r.hop v))

def twist := r.deck.tags.hom E (u.down r)

end Link

end Chord

namespace Trio

structure Link (t s : A.Trio) where
  a : t.l.Link s.l
  m : t.m.Link s.m
  b : t.h.Link s.h
  inj (P X x) : (m.f P).app X ((t.e P).i.app X x) =
    (s.e P).i.app X ((a.f P).app X x)
  proj (P X x) : (s.e P).p.app X ((m.f P).app X x) =
    (b.f P).app X ((t.e P).p.app X x)

namespace Link

variable {t t' : A.Trio} (u : Link t t')

lemma boundary (v) :
    ExtOne.post (u.a.twist r E) ((t.downE r E).boundary (L := scalars _ _) v) =
      (t'.downE r E).boundary ((u.b.twist r E).pre v) :=
  Extn.natural _ _ _ (u.m.twist r E) _
    (fun _ _ => LinearMap.ext fun _ => u.inj P _ _)
    (fun _ _ => LinearMap.ext fun _ => u.proj P _ _) v

lemma mark {B B' : A.Band} (c : t.Place B) (c' : t'.Place B')
    (f : B.Hom B')
    (h : ∀ X x, (f.app P).app X ((c.power P).app X x) =
      (c'.power P).app X ((u.a.f P).app X x)) (v) :
    f.post r E (c.mark r E v) = c'.mark r E ((u.b.twist r E).pre v) := by
  change Hyper.H.post (f.cycle r E) (Hyper.H.post (c.entryE r E) _) =
    Hyper.H.post (c'.entryE r E) ((t'.downE r E).boundary _).val
  rw [← u.boundary, ExtOne.val_post, Hyper.H.post_post, Hyper.H.post_post]
  exact LinearMap.congr_fun
    (Hyper.H.post_congr (by decide) (fun _ _ => LinearMap.ext fun _ => h _ _)) _

end Link

end Trio

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album

/-! ## Supports on the quotient stack -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open LinearAlgebra.Langlands

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported
variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}
variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (E : Twist Γ)

section

variable (A) [G.DivPull] [HaveOmega k]

def trio : A.Trio where
  lo P := (A.raw P).complex.A
  mid P := (A.raw P).complex.M
  lab P := fixed _ _ (Complexif (H.Labels G.Pt P))
  l := A.kerC
  m := A.loudC
  h := A.stamp
  e P := (A.raw_good P).complex.extn
  inj j _ := Complexif.ext (loud_i j _) (loud_i j _)
  π _ _ := rfl

def pins : A.trio.Pins where
  atPin P := (A.pin P).complex
  move := loud_pinC

variable {A} in
lemma mid_unmask {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) (x) :
    A.loud.map j ((A.bare Q).mid.app Y x) = (A.bare P).mid.app X (A.mid.map j x) :=
  Subtype.ext rfl

omit [G.DivPull] [HaveOmega k] in
variable {A} in
private lemma bare_coe {X : (A.D P).Test} (x) :
    ((A.bare P).kern.app X x).val = x.val :=
  congrArg (A.volume X) ((A.bare P).incl X x).symm

omit [G.DivPull] in
variable {A} in
lemma low_unmask {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) (x) :
    A.ker.map j ((A.bare Q).kern.app Y x) = (A.bare P).kern.app X (A.low.map j x) :=
  Subtype.ext <| (congrArg (A.ds.map j) (bare_coe x)).trans
    (bare_coe (A.low.map j x)).symm

variable {A} (p : A.Powers d₀)

def Powers.unmask : p.trio.Link A.trio where
  a := ⟨fun P => (A.bareC P).kern.cycle,
    fun j _ => Complexif.ext (low_unmask j _) (low_unmask j _)⟩
  m := ⟨fun P => (A.bareC P).mid.cycle,
    fun j _ => Complexif.ext (mid_unmask j _) (mid_unmask j _)⟩
  b := .id A.stamp
  inj P := (A.bareC P).incl
  proj P X x := congrArg ULift.up ((A.bareC P).proj X x)

end

namespace Dance

variable {U V : Off r.site.Test}

/-- Quiet profiles on the stack. -/
def calm (U : Off r.site.Test) : Submodule ℂ (r.Div E) where
  carrier := {v | ∀ l, v.val l ∈ A.quietC (U.pull r.incl.functor)}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy l := Submodule.add_mem _ (hx l) (hy l)
  smul_mem' _ _ hx l := Submodule.smul_mem _ _ (hx l)

lemma calm_mono (i : U ≤ V) : r.calm E V ≤ r.calm E U :=
  fun _ hv l => A.quietC_mono (fun _ hx => i hx) (hv l)

def hearCalm (v : r.calm E U) (l : E →L[ℂ] ℂ) : A.quietC (U.pull r.incl.functor) :=
  ⟨_,v.prop l⟩

variable [G.DivPull] [HaveOmega k]

omit [HaveOmega k] in
lemma voice_calm (v : r.calm E U) (X t l) :
    (r.send E (r.ch E v.val)).app X t l =
      (point (H.chLabel G.Pt P (r.hearCalm E v l).val)).app (r.up X) t := rfl

lemma pinned (v : r.calm E U) :
    (A.pins.down r E).Has U (r.send E (r.ch E v.val)) := by
  intro X hx
  apply A.pins.test
  intro l
  exact (A.pin P).complex.has (A.quiet_pinC _ (r.hearCalm E v l)) (r.up X) hx

/-- Relative class of a quiet invariant divisor tensor. -/
def hush (U : Off r.site.Test) :
    r.calm E U →ₗ[ℂ] RelOne r.site.J U (r.deck.tags.sys E (r.sys A.kerC)) where
  toFun v := (A.pins.down r E).boundary (r.pinned E v)
  map_add' _ _ := Extn.Pin.boundary_add _
    ((map_add ((r.send E).comp (r.ch E)) _ _).symm) _ _ _
  map_smul' _ _ := Extn.Pin.boundary_smul _ _
    ((map_smul ((r.send E).comp (r.ch E)) _ _).symm) _ _

lemma abs_hush (v : r.calm E U) :
    ExtOne.pre U.abs (r.hush E U v) =
      (A.trio.downE r E).boundary (r.send E (r.ch E v.val)) :=
  (A.pins.down r E).boundary_abs (r.pinned E v)

lemma mono_hush (i : U ≤ V) (v : r.calm E V) :
    ExtOne.pre (Off.widen i) (r.hush E V v) =
      r.hush E U ⟨_,r.calm_mono E i v.prop⟩ :=
  (A.pins.down r E).boundary_mono i (r.pinned E v)

lemma hear_hush (v : r.calm E U) (l) :
    ExtOne.post (Trio.Place.eval r E A.kerC l) (ExtOne.restrict r.incl.lifts (r.hush E U v)) =
      A.softC _ (r.hearCalm E v l) :=
  A.pins.slice r E l (r.pinned E v)
    ((A.pin P).complex.has (A.quiet_pinC _ (r.hearCalm E v l)))
    (fun X t => r.voice_calm E v (r.incl.obj X) t l)

variable {r s E} {F : Twist Δ} {b : r.Step s} {u : F →L[ℂ] E}
  {W : Off s.site.Test}

lemma calm_div (a : b.Allow u) (i : U ≤ W.pull b.F.functor)
    (v : s.calm F W) : Step.div a v.val ∈ r.calm E U := by
  have m {p} (hp : p ∈ A.quiet (W.pull s.incl.functor)) :
      G.divPull b.f p ∈ A.quiet (U.pull r.incl.functor) := by
    intro X hx
    apply A.mute_move
    obtain ⟨lift,-⟩ := b.lift (r.incl.obj X)
    exact A.mute_res lift (hp _ (i (X := r.incl.obj X) hx))
  exact fun l => ⟨m (v.prop (l.comp u)).1, m (v.prop (l.comp u)).2⟩

lemma hush_div (a : b.Allow u) (i : U ≤ W.pull b.F.functor) (v : s.calm F W) :
    ExtOne.post (a.fits.hom (b.onSys A.kerC))
      (ExtOne.pre (Off.widen i) (ExtOne.restrict b.F.lifts (s.hush F W v))) =
        r.hush E U ⟨_,calm_div a i v⟩ :=
  A.pins.transport a (s.pinned F v) (r.pinned E ⟨_,calm_div a i v⟩)
    i (fun _ t l => ULift.ext _ _ (by
      change renameC G H b.f (t.down • H.chLabel G.Pt Q (v.val.val (l.comp u))) = _
      rw [map_smul,rename_ch]
      rfl))

end Dance

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
