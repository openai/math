module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Seasoning
public import OAI.NumberTheory.Langlands.LatticeModifications.Prism

/-!
Low conditions for joint saturation in a specified window of assays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Billet.Pomade

open Supply _root_.Filter
set_option autoImplicit false

structure Window where
  permits {I : Type} (U : UFrame I) (A : Badges) (z : I → Badge → ℕ) : Prop

/-- Badge words used at this deck are in the permitted window. -/
def Window.Covers (q : Window) {I : Type} {U : UFrame I} (d : Deck U) : Prop :=
  ∀ᶠ i in U.f, ∀ A ⊆ (d.tray i).badges,
    q.permits (d.epoch.inn i) A (fun j => (d.tray j).badgeZoom)

abbrev slice (h : Face) (j : ℕ) := h.filter (fun c => c.1 = j)

lemma slice_slots {h : Face} {j : ℕ} (hj : j ∈ h.slots) :
    Face.slots (slice h j) = {j} := by
  apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr
  constructor
  · obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hj
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb,eb⟩)⟩
  · intro i h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hb).2

lemma extra_column (f : Face) (j : ℕ) : ∃ c : Col, c.1 = j ∧ c ∉ f := by
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset (f.image Prod.snd)
  exact ⟨(j,k),rfl, fun h => hk (Finset.mem_image_of_mem _ h)⟩

lemma slots_extended {A C : Badges} {c : Col}
    (slots : A.slots = {c.1}) (face : C.face = insert c A.face) : C.slots = {c.1} := by
  have eq (B : Badges) : B.slots = B.face.image Prod.fst := by
    rw [Badges.face, Finset.image_image]
    rfl
  rw [eq, face, Finset.image_insert, ←eq, slots, Finset.insert_eq_of_mem
    (Finset.mem_singleton_self _)]

open ArithmeticIntersections Arith Supply Wall Filigree Solo _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S}
variable {R : Type}

def extend {S : FieldSetup F} (X : Col → S.clock.Color)
    (f : Face) (y : S.clock.Color) (i : Col) : S.clock.Color := if i ∈ f then X i else y

variable (L : Lineup W R) (q : Window)

/-- Common saturation (pairwise) after expanding an assay on f to
also use the auxiliary color on c. All badges are at this slot. In the
expansion an original badge is fastest, and the new badges' zoom matches its zoom. -/
def Slow (f : Face) (c : Col) (Z : Col → S.clock.Color) : Prop :=
  ∀ {I : Type} (U : UFrame I) A z,
    q.permits U A z → Terrain.On U f A z → A.slots = {c.1} → (∀ b ∈ A, b.exp < 1) →
    ∀ C w, Terrain.On U (insert c f) C w → (∀ b ∈ C, b.exp < 1) →
    A ⊆ C → C.face = insert c A.face → Terrain.Aligned A z w →
    ∀ a ∈ A, Terrain.Fastest U w C a → (∀ i b, b ∉ A → w i b = w i a) →
    ∀ d d', ∃ m, ((L.pack (insert c f) Z).row d).Wins U C w m ∧
      ((L.pack (insert c f) Z).row d').Wins U C w m

variable {L q} {m : L.Seal}

/-- For each active slot and each slack, an expansion of that slot's
palette admitting both the saturation and sensor tests on this exhibit. -/
structure Test (e : Exhibit L m) (q : Window) (h : Face) (X : Col → S.clock.Color) : Prop where
  colors (d : R) : ∀ c ∈ h, S.clock.Strict (L.a.order false) (X c) ∧
    S.clock.Spread (Real.log (L.donor d).p) (X c)
  expansion : ∃ s : Seasoning (L.a.order false),
    ∀ j ∈ h.slots, ∀ u : Lift,
      let f := slice h j
      let Z := extend X f (s.hue u)
      ∃ c : Col, c.1 = j ∧ c ∉ f ∧ Slow L q f c Z ∧
        ∀ (x : e.s.I → ℤ) y, y ∈ e.market → L.Light (insert c f) Z (e.point x) y

variable {h : Face} {X : Col → S.clock.Color}

omit [VelocityKit] [Serre.Available] in
lemma extension_sip (s : Seasoning (L.a.order false)) (u : Lift) {j} (hj : j ∈ h.slots)
    {c : Col} (cj : c.1 = j) (fresh : c ∉ slice h j) :
    L.Sip h X (insert c (slice h j)) (extend X (slice h j) (s.hue u)) :=
  ⟨_,_,_, Finset.filter_subset _ _, (slice_slots hj).trans (congrArg _ cj.symm),
    fresh, s.rat u, s.short u, s.strict u, rfl, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩

omit [Serre.Available] in
theorem test_of_trip {e : Exhibit L m} (q : Window)
    (trip : L.Trip h X) (light : e.Bright h X) :
    Test e q h X := by
  obtain ⟨s⟩ := seasoning_exists (L.a.nodup false)
  refine ⟨trip.colors, s, ?_⟩
  intro j hj u f Z
  obtain ⟨c,cj,fresh⟩ := extra_column f j
  have sip : L.Sip h X (insert c f) Z := extension_sip s u hj cj fresh
  refine ⟨c,cj,fresh,?_,fun x y hy => light x y hy _ _ sip⟩
  intro I U A z _ _ slots _ C w hon _ _ face _ _ _ _ _ d d'
  obtain ⟨m,win⟩ := trip.arid _ _ sip U C w
    ⟨hon, by rw [slots_extended slots face, Finset.card_singleton]⟩
  exact ⟨m,win d,win d'⟩

end Billet.Pomade

end OAI.NumberTheory.Langlands.LatticeModifications
