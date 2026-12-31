module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Chimes

/-!
# Box hull

For mixed slots we need to buy products of pole jobs. One job rectangle,
at each constant price, has an envelope, with the simplex-volume cost
bound, and this envelope can be tested by radio plugs.
This room in the budget composes over Cartesian products via
the melody theorems of `../GlassDuet`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open Capsule Filter

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}

/-- Unit price cap in dimension n; supply the coefficient (coefficient
includes inverse depths; does not include the factorial). -/
def cap (n : ℕ) (r h : ℝ) :=
  if h ≤ 0 then 0 else r * (h ^ n / n.factorial)

def Hull (x : Capsule C X) (hx : x.Valid U) (v : Viewport U)
    (S : Set (Σ i, X i)) (n : ℕ) (r : ℝ) (p : ℝ → Plugs X) : Prop :=
  ∀ h, ∃ a, x.Sold hx v S h a ∧ TailLE a ⊥ (cap n r h) ∧
    (0 < h → x.Chimes v S h (p h) a)


variable {x : Capsule C X} {hx : x.Valid U} {v : Viewport U}
    {S : Set (Σ i, X i)} {h : ℝ}

/-! Broadcasts can be converted back to chimes (keeping countability),
by taking finite unions of the tests. -/

def sockets (t : Set (Σ i, X i)) (i) : Finset (X i) :=
  Classical.epsilon fun s => ∀ y, y ∈ s ↔ ⟨i, y⟩ ∈ t

def socketsFor (T : Set (Set (Σ i, X i))) : Plugs X :=
  Set.range fun s : Finset T => sockets (s.sup Subtype.val)

variable {T : Set (Set (Σ i, X i))}

omit [Serre.Available] [GenericKit] in
lemma sockets_countable (h : T.Countable) : (socketsFor T).Countable := by
  have := h.to_subtype
  exact Set.countable_range _

private lemma tuned {t : Set (Σ i, X i)} (w : (x.book hx v).Writes t) (sub : t ⊆ S) :
    x.Quote v S h ((x.book hx v).book.take (t.indicator fun _ => h)) (sockets t) := by
  obtain ⟨l, o, e⟩ := (lists_iff hx v).mp w
  have q : ∀ᶠ i in U.f, sockets t i = l i := by
    filter_upwards [e] with i hi
    have hi' : ∀ y, y ∈ sockets t i ↔ ⟨i, y⟩ ∈ t :=
      Classical.epsilon_spec (p := fun s : Finset (X i) => ∀ y : X i, y ∈ s ↔ Sigma.mk i y ∈ t)
        ⟨l i, hi⟩
    exact Finset.ext (fun y => (hi' y).trans (hi y).symm)
  have e' : ∀ᶠ i in U.f, ∀ y, y ∈ sockets t i ↔ ⟨i, y⟩ ∈ t :=
    (q.and e).mono fun _ hi => by rw [hi.1]; exact hi.2
  exact {
    card := o.card.imp fun _ b => (q.and b).mono fun _ hi => by rw [hi.1]; exact hi.2
    sub := e'.mono fun _ hi y hy => sub ((hi y).mp hy)
    shows := shows_trays w e' h }

lemma broadcasts_chimes [U.CI]
    (sub : ∀ t ∈ T, t ⊆ S) (b : (x.book hx v).book.Broadcasts S h T)
    {a} (ha : x.Sold hx v S h a) :
    x.Chimes v S h (socketsFor T) a := by
  classical
  let B := (x.book hx v).book
  let D (s : Finset T) := s.sup Subtype.val
  let A s := B.take ((D s).indicator fun _ => h)
  have w (s) : B.writes (D s) := by
    induction s using Finset.induction_on with
    | empty => exact B.writes_empty
    | @insert t s _ ih =>
      unfold D; rw [Finset.sup_insert]
      exact B.writes_union (b.writes _ t.property) ih
  have ssub (s) : D s ⊆ S := Finset.sup_le (fun t _ => sub _ t.property)
  have real (s) : x.Quote v S h (A s) (sockets (D s)) := tuned (w s) (ssub s)
  constructor
  · rintro _ ⟨s, rfl⟩
    exact (real s).toListOK
  intro ε he
  -- As in `OrderSheet.reach`, approach by the directed set of these readings.
  have m : Monotone A := by
    intro s t hst
    have m : D s ⊆ D t := Finset.sup_mono hst
    refine (B.files_tab (w s) _).take_mono (B.files_tab (w t) _) ?_
    refine Eventually.of_forall fun y hy => ?_
    by_cases e : y ∈ D s
    · rw [Set.indicator_of_mem e, Set.indicator_of_mem (m e)]
    · simp [e] at hy
  have i : Set.range A ⊆ Set.Icc ⊥ a := by
    rintro _ ⟨s, rfl⟩
    exact ⟨bot_le, (real s).le ha.covers⟩
  obtain ⟨d, up, ap⟩ := directed_rank_limit _ (Set.range_nonempty A)
    m.directed_le.directedOn_range
    (fun _ hh => rk_mono (i hh).2) (RankCC.complete _ _) i
  have le : a ≤ d := by
    refine ha.le (b.hears _ ?_).covers
    intro t ht
    have h : A {⟨t, ht⟩} ≤ d := up ⟨_, rfl⟩
    unfold A D at h
    rwa [Finset.sup_singleton] at h
  obtain ⟨_, ⟨s, rfl⟩, g⟩ := ap ε he
  exact ⟨_, ⟨s, rfl⟩, _, real s, lt_of_le_of_lt (gap_mono_left le _) g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
