module

public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Plot

/-!
# Arithmetic assembly scaffolding

A common type of station data for P45:
* `Script` is the root; think of one fixed background actor. `Theme` makes
  it yearwise if desired.
* A `Record` is a year's preparation. The type does not mention the
  geometry, gauges, clock frames, palette, or width window.
* `Records` the family over years: the `N` parameter for Travel.
* `Patch` sets agendas and desired scale, giving an arithmetic predicate
  `OK`. One may ask for this at many patches. A patch yields a fixed-palette
  plot.
* `Farm` puts patches across all palettes: yields a realm.

In applications, a fixed background over such a root yields a Tram
at each U-frame (and window parameter; for some roots it can vary).
The station scene with prices is built uniformly at each F : Face on
each set of records. Readiness depends heavily on actual geometry and
eligibility of the records; but the inclusion, entry, etc arrows can
be set up without reference to all these.

Part of P45 assembly plan. Not itself a theorem about the manuscripts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Travel Filter

namespace Script

@[ext]
structure Record (S : Script) where
  tray : Tray
  plan : S.Plan
  scale : Scale
  deriving Inhabited

/-- One year of a patch. -/
@[ext]
structure Request (S : Script) where
  agenda : Agenda S
  scale : Tray → Scale
  deriving Inhabited

end Script

/-- Actor family over years. -/
abbrev Theme (I : Type) := I → Script

abbrev Script.theme (S : Script) (I : Type) : Theme I := fun _ => S

namespace Theme

variable {I J : Type} {U : UFrame I}

abbrev pull (S : Theme I) (f : J → I) : Theme J := fun j => S (f j)

abbrev Records (S : Theme I) := ∀ i, (S i).Record

variable {S : Theme I}

abbrev Records.tray (x : S.Records) (i : I) := (x i).tray
abbrev Records.plan (x : S.Records) (i : I) := (x i).plan
abbrev Records.scale (x : S.Records) (i : I) := (x i).scale

def Agree (d : Deck U) (x y : S.Records) : Prop :=
  Agenda.Agree d x.plan y.plan

abbrev Patch (S : Theme I) := ∀ i, (S i).Request

abbrev Patch.agenda (A : S.Patch) (i : I) := (A i).agenda
abbrev Patch.scale (A : S.Patch) (i : I) := (A i).scale

namespace Patch

/-- The arithmetic preparation predicate. -/
structure OK (A : S.Patch) (d : Deck U) (x : S.Records) : Prop extends
    Agenda.OK A.agenda d x.plan where
  tray : ∀ᶠ i in U.f, x.tray i = d.tray i
  scale : ∀ᶠ i in U.f, ∀ t ∈ (d.tray i).kit.tokens,
    (x.scale i).factor t = (A.scale i (d.tray i)).factor t

def plot (A : S.Patch) (U : UFrame I) (F : Face) : Plot U S.Records F where
  time := Tempo.Valid
  works := A.OK
  agree := Agree

def write (A : S.Patch) (d : Deck U) (x : ∀ i, (S i).Plan) : S.Records :=
  fun i => ⟨d.tray i, x i, A.scale i (d.tray i)⟩

theorem write_ok {A : S.Patch} {d : Deck U} {x : ∀ i, (S i).Plan}
    (h : Agenda.OK A.agenda d x) : A.OK d (A.write d x) :=
  ⟨h, Eventually.of_forall (fun _ => rfl), Eventually.of_forall (fun _ _ _ => rfl)⟩

end Patch

structure Farm (S : Theme I) (U : UFrame I) (P : Type*) where
  pal : P → Prop
  patch : P → S.Patch

namespace Farm

variable {P : Type*}

def realm (A : S.Farm U P) : Realm U P S.Records where
  pal := A.pal
  time := Tempo.Valid
  works d p := (A.patch p).OK d
  agree := Agree

variable [Canvas P]

theorem realm_plot (A : S.Farm U P) (p : P) :
    A.realm.plot p = (A.patch p).plot U (shape p) := rfl

end Farm
end Theme
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme

open Supply Travel Filter

open scoped Classical

/-- Assembly law: arithmetic extension in a deck from compatible prescriptions.
To be derived from the agenda extension theorem. -/
class GrowLaw : Prop where
  extend {I : Type} {U : UFrame I} {S : Theme I} {A : S.Patch} {d : Deck U} :
    d.Valid → d.Nonempty → Agenda.Can A.agenda d →
    ∀ Z : Finset (Deck U × S.Records),
      (∀ x ∈ Z, x.1 ⊆ d ∧ x.1.Nonempty ∧ Agenda.OK A.agenda x.1 x.2.plan) →
      (∀ x ∈ Z, ∀ y ∈ Z, (x.1 ∩ y.1).Nonempty → Agree (x.1 ∩ y.1) x.2 y.2) →
      ∃ n, A.OK d n ∧ ∀ x ∈ Z, Agree x.1 x.2 n

variable {I : Type} {U : UFrame I} {S : Theme I}

theorem agree_equivalence (d : Deck U) : Equivalence (Agree (S := S) d) where
  refl _ := Eventually.of_forall fun _ _ _ => rfl
  symm h := h.mono fun _ h w hw => (h w hw).symm
  trans h k := (h.and k).mono fun _ e w hw => (e.1 w hw).trans (e.2 w hw)

private theorem mix {s t : Tempo U} (hs : s.Valid) (ht : t.Valid) (h : s ≤ t) :
    (hybrid s t).Valid := by
  suffices s.design.hi ≤ t.design.hi from ⟨hs.design,ht.regime,this.trans ht.separated⟩
  rcases h.1 with e|e
  · rw [e]
  · exact e.2.2

def Patch.Can (A : S.Patch) (U : UFrame I) (F : Face) : Prop :=
  ∀ d, (A.plot U F).Layout d → Agenda.Can A.agenda d

theorem Patch.Can.valid [GrowLaw] {A : S.Patch} {F} (h : A.Can U F) :
    (A.plot U F).Valid where
  tempo := id
  mix := mix
  equiv := agree_equivalence
  extend hl Z hs e := by
    obtain ⟨n, g, a⟩ := GrowLaw.extend (A := A) hl.valid hl.nonempty (h _ hl) Z
      (fun x hx => ⟨(hs x hx).1, (hs x hx).2.nonempty, (hs x hx).2.works.toOK⟩) e
    exact ⟨n,⟨hl,g⟩,a⟩

namespace Farm

variable {P : Type*} [Canvas P] [Preorder P]

structure Ready (A : S.Farm U P) : Prop where
  joined : A.realm.Joined
  shape_mono {p q} : A.pal p → A.pal q → p ≤ q → shape p ⊆ shape q
  can {p d} : A.realm.Layout d p → Agenda.Can (A.patch p).agenda d
  prior {p q d m} : A.realm.Station d p m → A.pal q → p ≤ q →
    Agenda.OK (A.patch q).agenda d m.plan

variable {A : S.Farm U P}

theorem Ready.valid [GrowLaw] (h : A.Ready) : A.realm.Valid where
  joined := h.joined
  shape_mono := h.shape_mono
  tempo := id
  mix := mix
  equiv := agree_equivalence
  extend {d p} hl Z hs e := by
    obtain ⟨n, g, a⟩ := GrowLaw.extend (A := A.patch p)
      hl.valid (hl.top.imp fun _ => And.left) (h.can hl) Z
      (fun x hx => let ⟨hd,_,hle,u⟩ := hs x hx
                   ⟨hd, u.top.imp fun _ => And.left, h.prior u hl.pal hle⟩) e
    exact ⟨n,⟨hl,g⟩,a⟩

theorem Ready.patch (h : A.Ready) {p} (hp : A.pal p) : (A.patch p).Can U (shape p) :=
  fun _ g => h.can (A.realm.layout_plot hp g)

end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Theme
