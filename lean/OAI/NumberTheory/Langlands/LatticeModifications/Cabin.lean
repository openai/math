module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.IssueRise

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Cabin

Comparing payments over an earlier pilot.

The pilot may enter through a much smaller direction than the paying
desk; or it could already be at a paying direction. Rebase both
before and after payment so the pilot can issue any eligible script.
A crossing pair of legs rolls the whole payment forward, including
the sale, and the earlier issues agree.

This puts the pilot in position to issue even *new* scripts (eligible
at the next desk through the original pilot prices), and to transport
further while retaining those issues.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory Lab DG

variable {κ ν σ : Type} {M : Lab κ} {N : Lab ν} {d : Direction M} {e : Direction N}
  {L : Lab σ} {A : Scene L}

/-- Old lab replaced by pilot lab. -/
@[implicit_reducible]
def Direction.cabin (d : Direction M) (L : Lab σ) (p : Route σ d.desk.ι) :
    Direction L where
  desk := d.desk
  cone := d.cone
  old := p

namespace Till

variable {S : Till d} {T : Till e} {J : Graph} {B : Lab d.desk.ι} {p : Route σ d.desk.ι}
  {dim dim' : ℕ}

@[implicit_reducible]
def cabin (S : Till d) (L : Lab σ) (p : Route σ d.desk.ι) : Till (d.cabin L p) :=
  ⟨S.home, S.mark⟩

theorem Valid.cabin (h : S.Valid dim) (v : (d.cabin L p).Valid) :
    (S.cabin L p).Valid dim where
  direction := v
  bench := h.bench
  law := h.law
  moves := h.moves
  top := h.top
  register := {
    direction := v
    bench := h.register.bench
    top := h.register.top
    laws := h.register.laws
    reads := fun b => h.register.reads b
    bound := fun c X => h.register.bound
      ⟨c.sound,c.pos,c.nn,c.budget⟩ X
  }

/-- Pilot's passbook for issuing. -/
@[implicit_reducible]
def cabinBook (S : Till d) (A : Scene L) (p : Route σ d.desk.ι) (g : A.seed.Rep S.home.C.Obj) :
    A.Passbook (d.cabin L p) where
  till := S.cabin L p
  seed := g

variable {m : Seal.Mode}

/-- Pilot's authorization: entry via a seed and receipt at rate `r`. -/
structure Manifest (S : Till d) (A : Scene L) (m : Seal.Mode) (p : Route σ d.desk.ι)
    (g : A.seed.Rep S.home.C.Obj) (r : ℝ) : Prop where
  finite : Finite σ
  ready : A.Ready
  direction : (d.cabin L p).Valid
  sold : A.SoldAt m S.home p g r

theorem Manifest.valid {g r} (h : S.Manifest A m p g r) (u : S.Valid dim) :
    (S.cabinBook A p g).Valid m dim :=
  ⟨h.finite,u.cabin h.direction,h.sold.sold⟩

/-- Pair of crossing legs; the pilot may enter via `J` through board prices in `B`. -/
structure Bridge (S : Till d) (T : Till e) (B : Lab d.desk.ι) (f : d.desk.Hom e.desk)
    (g : J.Rep S.home.C.Obj) (g' : J.Rep T.home.C.Obj) (s : ℝ) : Prop where
  zero : f.route 0 = 0
  safe : f.route.Safe d.cone e.cone
  legs : ∃ (V : Venue B) (x : J.Rep V.C.Obj)
      (F : V.C ⟶ S.home.C) (G : V.C ⟶ (T.home.defer B f.route).C),
    S.Showcase V F ∧
    V.Leg (T.home.defer B f.route) B (.id _) (.id _) G s ∧
    S.Cross V F T f G ∧
    Nonempty (x.post F.h ≅ g) ∧
    Nonempty (x.post G.h ≅ g'.post (T.home.delay B f.route).h)

namespace Bridge

variable {s : ℝ} {f : d.desk.Hom e.desk} {g : J.Rep S.home.C.Obj} {g' : J.Rep T.home.C.Obj}
  (b : S.Bridge T B f g g' s)

include b

theorem pre {H : Graph} (i : H.Map J) : S.Bridge T B f (g.pre i) (g'.pre i) s where
  zero := b.zero
  safe := b.safe
  legs := by
    obtain ⟨V,x,F,G,h,l,c,⟨j⟩,⟨j'⟩⟩ := b.legs
    exact ⟨V,x.pre i,F,G,h,l,c,
      ⟨(Graph.Rep.preF i).mapIso j⟩,⟨(Graph.Rep.preF i).mapIso j'⟩⟩

theorem pass : (d.cabin L p).Pass (e.cabin L (f.route.comp p)) (.id _) f :=
  ⟨rfl,b.zero,(Direction.Pass.refl (d.cabin L p)).safe,b.safe,rfl⟩

theorem direction (v : (d.cabin L p).Valid) : (e.cabin L (f.route.comp p)).Valid := by
  refine ⟨?_,b.safe.comp v.safe⟩
  change f.route ((d.cabin L p).old 0) = 0
  rw [v.zero,b.zero]

end Bridge

theorem Showcase.cabin {V : Venue B} {F : V.C ⟶ S.home.C} (h : S.Showcase V F) :
    (S.cabin L p).Showcase V F :=
  ⟨h.staffed,h.includeTube,h.leg,h.pool⟩

namespace Bridge

variable {s r : ℝ} {f : d.desk.Hom e.desk}
  {g : A.seed.Rep S.home.C.Obj} {g' : A.seed.Rep T.home.C.Obj}
  (b : S.Bridge T B f g g' s) (u : S.Valid dim) (v : T.Valid dim')
  (k : p.Safe L B) (h : S.Manifest A m p g r)

include b k

lemma rise : (S.cabinBook A p g).Rise (T.cabinBook A (f.route.comp p) g') (.id _) f := by
  obtain ⟨V,x,F,G,a,l,c,j,j'⟩ := b.legs
  exact ⟨B,V,x,F,G,s,k,a.cabin,l,c,j,j'⟩

include u v h
variable [BookLaw] [Price.InitialAPI] [SealLaw]

/-- Roll forward: in particular the pilot can issue new scripts by going to the next desk. -/
theorem roll : T.Manifest A m (f.route.comp p) g' (r*s) where
  finite := h.finite
  ready := h.ready
  direction := b.direction h.direction
  sold := by
    obtain ⟨V,x,F,G,a,l,_,⟨j⟩,⟨j'⟩⟩ := b.legs
    have vv := v.cabin (b.direction h.direction)
    have z : T.home.License B f.route :=
      ((a.cabin (L := L) (p := p)).right vv.toReady b.pass :)
    have := h.finite
    have w := a.staffed.license k
    have hx : A.SoldAt m V p x r := by
      apply (h.ready.soldAt_leg w (h.valid u).license (a.leg.restrict k)).mpr
      rw [mul_one]
      exact h.sold.of_iso j.symm
    have hz := z.staffed.license k
    have hy := (h.ready.soldAt_leg w hz (l.restrict k)).mp hx
    apply (h.ready.soldAt_leg (z.restrict k) hz (z.leg.restrict k)).mpr
    rw [mul_one]
    exact hy.of_iso j'

/-- Preservation on all pilot-eligible scripts: even ones not previously eligible at the
original base of the first desk, and even via further issuances later. -/
theorem issue {x} (c : (d.cabin L p).Eligible x) :
    (T.cabinBook A (f.route.comp p) g').issue m (f.script x) = (S.cabinBook A p g).issue m x := by
  have vv := (b.roll u v k h).valid v
  have e := (b.rise k).right b.pass h.ready (h.valid u) vv.valid c
  have := h.finite
  exact e.tender_eq h.ready vv.license (vv.valid.register.through_old (c.pass b.pass))

end Bridge

end Till

end OAI.NumberTheory.Langlands.LatticeModifications
