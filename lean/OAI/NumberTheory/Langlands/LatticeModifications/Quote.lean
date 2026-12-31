module

public import OAI.NumberTheory.Langlands.LatticeModifications.OrdinaryScript
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable
public import OAI.NumberTheory.Langlands.LatticeModifications.Rally

/-!
# Arithmetic recipes

* At each year a wire system `W`. Its arithmetic script is the
  ordinary one (with a trivial adjustment to avoid using proposed
  values at the empty word).
* `Quote` is a suite of tests, used to form the arithmetic agenda.
  We will only test single-slot, nonempty words. Compatibility in
  the script applies to *all* words.
* `Purse` for a family of years. We mostly consider this under an
  era (e.g., a microscopic limit, or taking an epoch):
  at each single-slot layout, eligibility is `Pass`.
* Across eras: `Feeds`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply
open scoped Ac

namespace Ordinary

variable {K : Ac.{0}} [Tensor K] (b : Book K Sigil) (W : WireSys K)

def plug (x : (script b W).Plan) : (script b W).Plan :=
  fun a => if a = ∅ then (⊤ : W.pred (b.v a)) else x a

/-- Ordinary script avoiding empty inputs. -/
def role : Script where
  entry := (script b W).entry
  tie w p x := (script b W).tie w p (plug b W x)
  twice _ _ _ := (script b W).twice ..
  empty_unique _ _ _ _ := (script b W).empty_unique ..
  localize p e := (script b W).localize p (fun a h => by
    unfold plug; rw [e a h])

variable {b W}


set_option backward.isDefEq.respectTransparency.types false in
lemma plug_eq {x : (script b W).Plan}
    (e : x ∅ = (⊤ : W.pred (b.v ∅))) : plug b W x = x := by
  funext a
  unfold plug
  split
  · subst a; exact e.symm
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma role_iff (a) (x : (role b W).Plan) : x.On a ↔ On b W a x := by
  have t : (role b W).tie ∅ (x ∅) x = (⊤ : W.pred (b.v ∅)) := by
    simp [role, script, not_single_empty, bound_empty]
  constructor
  · intro h y hy
    have u := plug_eq ((h ∅ (Finset.empty_subset _)).symm.trans t)
    exact ((script b W).localize (x y) (fun z _ => congrFun u.symm z)).trans (h y hy)
  · intro h y hy
    have u := plug_eq h.empty
    exact ((script b W).localize (x y) (fun z _ => congrFun u z)).trans (h y hy)

end Ordinary

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {I J : Type}

namespace Backdrop

variable (B) (S)

abbrev lib :=
  B.rep.lib (S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤)

abbrev script (W : WireSys B.N) := Ordinary.role (B.lib S) W

abbrev theme (X : I → WireSys B.N) : Theme I := fun i => B.script S (X i)

end Backdrop

namespace Tender


abbrev Quote (S : FieldSetup F) (W : WireSys B.N) :=
  ∀ w, Query (B.Cuts S W w)

abbrev Purse (S : FieldSetup F) (X : I → WireSys B.N) :=
  ∀ i, Quote S (X i)

variable {W : WireSys B.N} {X : I → WireSys B.N} {Y : J → WireSys B.N}

def agenda (q : Quote S W) : Agenda (B.script S W) :=
  fun w p n => Ordinary.Single w → q w n p

abbrev agendas (q : Purse S X) := fun i => agenda (q i)

abbrev lot (A : Badges) (z : I → Badge → ℕ) (i : I) := A.withZoom (z i)

abbrev Pass (q : Purse S X) (U : UFrame I) (A : Badges) (z : I → Badge → ℕ)
    (x : Bid S X (lot A z)) :=
  Query.Pass U.f (fun i => q i (lot A z i)) x

structure Rate (U : UFrame I) (f : Face) (A : Badges) (z : I → Badge → ℕ)
    : Prop extends Terrain.On U f A z where
  single : A.slots.card = 1

def Refines (q q' : Purse S X) (U : UFrame I) (f : Face) : Prop :=
  ∀ A z, Rate U f A z → ∀ x, Pass q U A z x → Pass q' U A z x

def Rich (q : Purse S X) (U : UFrame I) (f : Face) : Prop :=
  ∀ A z, Rate U f A z → ∃ x, Pass q U A z x


def Fast (U : UFrame I) (f : Face) (a : I → Sigils) : Prop :=
  ∃ A z, Terrain.On U f A z ∧ a =ᶠ[U.f] lot A z

lemma Fast.reindex {U : UFrame I} {V : UFrame J} {f : Face} {a : I → Sigils}
    (h : Fast U f a) (r : V.Reindex U) : Fast V f (a ∘ r) := by
  obtain ⟨A,z,h,e⟩ := h
  exact ⟨A,z ∘ r,⟨h.face,h.flight.reindex r⟩,r.tendsto.eventually e⟩

lemma pass_iff {q : Purse S X} {U : UFrame I} {A : Badges} {z}
    {x : Bid S X (lot A z)} :
    Agenda.Pass (agendas q) U (lot A z) x ↔
      (A.slots.card = 1 → Pass q U A z x) := by
  simp only [Agenda.Pass, agendas, agenda, Ordinary.Single, lot, Badges.forget_withZoom]
  by_cases h : A.slots.card = 1
  · simp only [h,true_implies]
    exact .rfl
  · simp [h]


abbrev Drop (X : I → WireSys B.N) (Y : J → WireSys B.N) :=
  ∀ i, (X i).Junction Y

def reel (S : FieldSetup F) (k : W.Junction Y) :
    (B.script S W).Reel (B.theme S Y) := ⟨fun _ => k.rel⟩

def cable (S : FieldSetup F) (k : Drop X Y) :
    (B.theme S X).Cable (B.theme S Y) := fun i => reel S (k i)

variable {U : UFrame I} {V : UFrame J}

def Falls (k : Drop X Y) (b : U.Branch V) :=
  ∀ᶠ i in U.f, (k i).Valid (b.over i)


def Pays (k : Drop X Y) (b : U.Branch V) {a : I → Sigils}
    (x : Bid S X a) (y : Bid S Y (a ∘ b.base)) :=
  ∃ chart : ∀ i j, B.Cuts S (Y j) (a i),
    (∀ᶠ i in U.f, (k i).rel (x i) (chart i)) ∧
    ∀ᶠ j in V.f, chart (b.base j) j = y j

def Feeds (k : Drop X Y) (b : U.Branch V) (f : Face)
    (p : Purse S X) (q : Purse S Y) :=
  ∀ A z, Rate U f A z → ∀ x y, Pays k b (a := lot A z) x y →
    Pass p U A z x → Pass q V A (z ∘ b.base) y

abbrev actual [GenericKit.{0}] [VelocityKit.{0}] (o : Outpost B)
    {l : S.Scope o.p} {y : ℕ → S.QuakeShape} (T : I → Terrain l y) :
    Purse S (fun _ : I => o.sys) :=
  fun i => Terrain.tender o (T i)

section
variable [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p}
  {y : ℕ → S.QuakeShape}

abbrev hike (r : Mission.Run X o l y) : Purse S X :=
  fun i => (r i).tender

end


/-- Tests preserved under repair to proper, passing subwords.
    (No consistency assumption on these subwords.) -/
def Supple (q : Purse S X) (U : UFrame I) (f : Face) : Prop :=
  ∀ A z, Rate U f A z → ∀ x, Pass q U A z x →
    ∀ y : ∀ i, (B.script S (X i)).Plan,
      (∀ a : Badges, a ⊂ A → a.slots.card = 1 → Pass q U a z (fun i => y i _)) →
        Pass q U A z (fun i => (B.script S (X i)).tie _ (x i) (y i))

structure Ripe (q : Purse S X) (U : UFrame I) (f : Face) : Prop where
  rich : Rich q U f
  supple : Supple q U f

/-- E.g. a conjunction of tenders. -/
theorem Supple.of_forall {ι : Sort*} {p : ι → Purse S X} {q : Purse S X} {f : Face}
    (h : ∀ j, Supple (p j) U f)
    (e : ∀ A z, Rate U f A z → ∀ x, Pass q U A z x ↔ ∀ j, Pass (p j) U A z x) :
    Supple q U f := by
  intro A z r x hx y hy
  refine (e A z r _).mpr fun j => h j A z r x ((e A z r _).mp hx j) y ?_
  exact fun a ha ca =>
    (e a z ⟨r.toOn.sub ha.1,ca⟩ _).mp (hy a ha ca) j

end Tender
end OAI.NumberTheory.Langlands.LatticeModifications
