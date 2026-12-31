module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission

/-!
# Repeating an appointment

Agreement criteria for buyers at the same terrain appointment (literally,
or just around their active palette), comparing in the presence of new
centers on a larger era clock.

* `Encore`: new appointment same year, larger angles.
* `Escrow`: new actual terrain after branching.
* `Pact`: new appointment at a new era clock.

In `Pact` a year of the old appointment can run over years of the new
appointment (coming from that year through `b`), and angular labels at
the new appointment. Reading angles in the old appointment via a
reindexing, the terrain stance must remain on the active palette.
We also need the crossings to commute through the given tracks. This last
condition says that, to take a predicate through the old crossing before
reindexing, we could instead first go through the junction `k` then the
new crossing (up to distances going to zero on this clock).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {y : ℕ → S.QuakeShape}
    {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
    {U : UFrame I} {V : UFrame J}

structure Mirror {p : Nat.Primes} {l : S.Scope p} (f : Face)
    (t u : Terrain l y) : Prop where
  venue : t.venue = u.venue
  colors : ∀ c ∈ f, t.colors c = u.colors c
  side : ∀ c ∈ f, t.side c = u.side c

namespace Mirror
variable {p : Nat.Primes} {l : S.Scope p} {f : Face} {t u : Terrain l y}

lemma refl (f) (t : Terrain l y) : Mirror f t t :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma mono (h : Mirror f t u) {g} (s : g ⊆ f) : Mirror g t u :=
  ⟨h.venue, fun c a => h.colors c (s a), fun c a => h.side c (s a)⟩
end Mirror

variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p}

def Repeats {W : WireSys B.N} (f : Face) (m : Mission W o l y)
    (V : UFrame J) (k : W.Junction (fun _ : J => o.sys)) (T : J → Terrain l y) :=
  ∃ φ : V.Reindex m.U, (∀ᶠ j in V.f, Mirror f (m.terrain (φ j)) (T j)) ∧
    ∀ (w : Sigils) (x : B.Cuts S W w) z, m.Shadow x z → k.rel x (fun j => z (φ j))

def Encore (f : Face) (U : UFrame I) (r s : Mission.Run W o l y) :=
  ∀ᶠ i in U.f, Repeats f (r i) (s i).U (s i).crossing (s i).terrain

def Escrow (f : Face) (b : U.Branch V)
    (k : ∀ i, (W i).Junction (fun _ : J => o.sys))
    (r : Mission.Run W o l y) (T : J → Terrain l y) :=
  ∀ᶠ i in U.f, Repeats f (r i) (b.over i) (k i) T

/-- Going through a junction then a mission, up to distances tending to zero. -/
def nested {W : WireSys B.N} (V : UFrame J) (k : W.Junction Y)
    (s : Mission.Run Y o l y) : W.Junction (fun _ : s.Log => o.sys) where
  rel x z := ∃ p, ∃ q : s.Log → _, k.rel x p ∧
    (∀ᶠ j in V.f, (s j).crossing.rel (p j) (fun a => q ⟨j,a⟩)) ∧
    Tendsto (fun h => dist (q h) (z h)) (s.during V).f (𝓝 0)

def Pact (f : Face) (b : U.Branch V) (k : ∀ i, (W i).Junction Y)
    (r : Mission.Run W o l y) (s : Mission.Run Y o l y) :=
  ∀ᶠ i in U.f, Repeats f (r i) (s.during (b.over i))
    (nested (b.over i) (k i) s) s.site

variable {f g : Face} {r : Mission.Run W o l y} {b : U.Branch V}

lemma Repeats.self {W : WireSys B.N} (m : Mission W o l y) :
    Repeats f m m.U m.crossing m.terrain :=
  ⟨UFrame.Reindex.id _, Eventually.of_forall fun _ => Mirror.refl ..,
    fun _ _ _ h => h⟩

lemma Encore.refl : Encore f U r r :=
  Eventually.of_forall fun _ => Repeats.self _

lemma Repeats.mono {W : WireSys B.N} {m : Mission W o l y}
    {k T} (h : Repeats f m V k T) (s : g ⊆ f) :
    Repeats g m V k T := by
  obtain ⟨φ, he, a⟩ := h
  exact ⟨φ, he.mono (fun _ hj => hj.mono s), a⟩

lemma Encore.mono {r'} (h : Encore f U r r') (s : g ⊆ f) :
    Encore g U r r' :=
  Eventually.mono h fun _ hi => hi.mono s

lemma Escrow.mono {k T} (h : Escrow f b k r T) (s : g ⊆ f) :
    Escrow g b k r T :=
  Eventually.mono h fun _ hi => hi.mono s

lemma Pact.mono {r' : Mission.Run Y o l y} {k} (h : Pact f b k r r') (s : g ⊆ f) :
    Pact g b k r r' :=
  Eventually.mono h fun _ hi => hi.mono s

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
