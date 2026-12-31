module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Spotlight

/-!
# A roster of labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Role Crystal
open scoped Classical Finset

/-- Palette for repeated access at differing sizes. The arch assignment
can be fixed *before* the sizes. -/
lemma Trellis.persistent {ι A X : Type} [Finite X] [Fintype ι] [Fintype A]
    (f : Seat ι A → X) :
    ∃ p : A → X, ∀ n, ∃ r : Trellis ι A, r.All ∧ r.Counts n ∧
      ∀ s ∈ r.seats, f s = p s.1 := by
  by_contra! bad
  choose n e using bad
  obtain ⟨bound, hb⟩ := (Set.finite_range n).bddAbove
  obtain ⟨p, r, a, c, g⟩ := Trellis.palette f bound
  obtain ⟨s, q, le, c⟩ := Trellis.shrink (m := n p) c
    (fun x _ => hb (Set.mem_range_self p) x)
  obtain ⟨t, m, no⟩ := e p s (fun x => q.symm ▸ a x) c
  exact no (g t (le m))

namespace Hall

variable {k : ℕ} {N : Plinth r.v k} {z : Dance S} {v : Viewport U}
    {h : Hall N v z} {c : ℝ}

structure Roster (h : Hall N v z) (c : ℝ) where
  seats : h.Room
  all (i) : (seats i).All
  count (i) : (seats i).Counts fun _ => teeth r h.lead c i

/-- For a single role's active pitch, a.e. there is an arch price list
readable at all sizes and read off by the reference seats. -/
def Roster.Uniform (r : h.Roster c) (pitch : ∀ i, h.Seat i → Singer.Pitch) :=

  ∀ᶠ i in U.f, ∃ p : h.Arch i → Singer.Pitch,
    (∀ s ∈ (r.seats i).seats, pitch i s = p s.1) ∧
      ∀ n, ∃ t : h.Crowd i, t.All ∧ t.Counts n ∧ ∀ s ∈ t.seats, pitch i s = p s.1

lemma roster (pitch : Pitcher h.Seat) (c) (book : Finset Singer.Pitch) :
    ∃ r : h.Roster c, ∀ a ∈ h.actors,
      (∀ᶠ i in U.f, ∀ s, pitch i s a ∈ book) →
        r.Uniform (fun i s => pitch i s a) := by
  let notes := insert mute book
  let clip (p : Singer.Pitch) : ↥notes :=
    if hp : p ∈ book then ⟨p, Finset.mem_insert_of_mem hp⟩ else ⟨mute, Finset.mem_insert_self ..⟩
  let color (i) (s : h.Seat i) (a : h.actors) := clip (pitch i s a)
  choose p g using fun i => Trellis.persistent (color i)
  choose t a counts ok using fun i => g i (fun _ => teeth r h.lead c i)
  refine ⟨⟨t, a, counts⟩, fun b hb bd => bd.mono fun i hi => ?_⟩
  let x j := (p i j ⟨b, hb⟩).val
  have read (s) (e : color i s = p i s.1) : pitch i s b = x s.1 := by
    unfold x
    rw [← e]
    dsimp only [color, clip]
    rw [dite_eq_left (hi s)]
  refine ⟨x, fun _ hs => read _ (ok i _ hs), fun n => ?_⟩
  obtain ⟨s, a, e, m⟩ := g i n
  exact ⟨_, a, e, fun _ hs => read _ (m _ hs)⟩

lemma Roster.full (q : h.Roster c) (i) : (q.seats i).localSet = Finset.univ :=
  Finset.eq_univ_of_forall (q.all i)

lemma Roster.house (q : h.Roster c) (hc : 0 < c) : House q.seats h.lead := by
  refine ⟨c, hc, .of_forall fun i =>
    ⟨?_, fun x hx j => (q.count i x hx j).le⟩⟩
  obtain ⟨b⟩ := h.branch_ne h.lead i
  exact ⟨b, (q.full i).trans (h.aisle_lead i b).symm⟩

lemma Roster.weigh (q : h.Roster c) (i) (w : h.Arch i → ℝ) :
    ∑ s ∈ (q.seats i).seats, w s.1 = ∑ x, crowd r h.lead c i * w x := by
  rw [Trellis.sum (q.count i), q.full]
  rfl

lemma Roster.mass (q : h.Roster c) (hc : 0 ≤ c) (ad : h.Admits h.lead) :
    Tendsto (fun i => #(q.seats i).seats * stake r h.lead i)
      U.f (𝓝 (N.area * c ^ Fintype.card (Ax S))) := by
  obtain ⟨_, pace⟩ := ad.rate
  refine (h.stand.net.count.mul (pace.crowd_limit hc)).congr fun i => ?_
  rw [Trellis.card (q.count i), q.full, Finset.card_univ, Fintype.card_fin]
  unfold crowd
  field_simp [(r.sideMass_pos _ _).ne']

end Hall

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
