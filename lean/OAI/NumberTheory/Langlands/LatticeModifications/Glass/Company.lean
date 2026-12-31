module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Placard

/-!
# A bank company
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

open scoped Classical
open Chorale Role Crystal
variable {v : Viewport U} {d : Day Z (Ax S)} {N : Stand r.v Z}
  {h : Theater N v} {c : Cast Z}

variable {n : Type} {tr : Troupe r U n}

/-- Left leads together with right leads. -/
structure Company (tr : Troupe r U n) (Z : Finset ℕ) where
  lead : Cast Z
  slow : n → Cast Z
  parent : tr.parent.Casts lead
  left (j) : (tr.left j).Casts lead
  right (j) : (tr.right j).Casts (slow j)
  separate (k) : Function.Injective fun j => (slow j).lead k

namespace Company

lemma make (bk : tr.Booked N)
    (dom : ∀ j, BoxOffice.Dominates r U Z (tr.X j) tr.G)
    (dv : BoxOffice.Diverse r U Z tr.Y ∨ Subsingleton n) :
    Nonempty (Company tr Z) := by
  obtain ⟨lead, p⟩ := Role.casts bk.z.slots
  choose slow right using fun j => Role.casts (bk.y' j).slots
  refine ⟨lead, slow, p, ?_, right, ?_⟩
  · intro j
    exact p.mono (Y := tr.left j) (tr.cat j).left (L := Z) le_rfl (fun k => by
      obtain ⟨a, fast, mem⟩ := dom j k
      exact p.uniq fast ▸ mem)
  · intro k
    rcases dv with dv|dv
    · obtain ⟨f, inj, m⟩ := dv k
      have : f = fun j => (slow j).lead k :=
        funext fun j => ((right j).uniq (m j)).symm
      exact this ▸ inj
    · exact fun _ _ _ => Subsingleton.elim ..

variable (co : Company tr Z)

/-- Right lead injection. -/
def rows : n × Z ↪ Badge where
  toFun jk := (co.slow jk.1).embed jk.2
  inj' := by
    rintro ⟨j, k⟩ ⟨i, l⟩ e
    change (co.slow j).lead k = (co.slow i).lead l at e
    have : k = l := Subtype.ext (by rw [← (co.slow j).slot, e, (co.slow i).slot])
    subst l
    rw [co.separate k e]

lemma rows_mem (jk) : co.rows jk ∈ tr.parent.A :=
  (tr.cat jk.1).right ((co.right jk.1).mem _)

lemma spare : Spare co.rows co.lead.embed := by
  rintro k ⟨⟨j, l⟩, e⟩
  have hy := (co.right j).mem l
  change (co.slow j).lead l = co.lead.lead k at e
  rw [e] at hy
  exact Finset.disjoint_left.mp (tr.cat j).disj ((co.left j).mem k) hy

lemma slower (j k) : (co.slow j).lead k ≠ co.lead.lead k :=
  fun e => co.spare k ⟨(j, k), e⟩

lemma lead_silent (q) {j} {a} (ha : a ∈ tr.Y j) :
    co.lead.tint q a = 0 :=
  voice_else _ _ _ (by
    rintro ⟨k, rfl⟩
    exact Finset.disjoint_left.mp (tr.cat j).disj ((co.left j).mem k) ha)

/-- Parent pitch axes vary on right leads, sitting high (`G`) on left leads. -/
def united (d : Day Z (Ax S)) :=
  voice co.rows (d.noteTint co.lead)

lemma united_mono : Monotone (co.united d) := voice_mono _ _

lemma united_zero : co.united d 0 = d.noteTint co.lead := by
  funext a
  by_cases h : a ∈ Set.range co.rows
  · obtain ⟨⟨j, k⟩, rfl⟩ := h
    rw [united, voice_apply]
    exact (co.lead_silent _ ((co.right j).mem k)).symm
  exact voice_else _ _ _ h

lemma west (j) (s : Z → ℝ) (a) (ha : a ∈ tr.X j) :
    co.united d (Singer.row j s) a = d.noteTint co.lead a := by
  by_cases h : a ∈ Set.range co.rows
  · obtain ⟨⟨i, k⟩, rfl⟩ := h
    have ne : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp (tr.cat i).disj ha ((co.right i).mem k)
    rw [united, voice_apply, Singer.row, ite_eq_right ne]
    exact (co.lead_silent _ ((co.right i).mem k)).symm
  exact voice_else _ _ _ h

lemma east (j) (s : Z → ℝ) (a) (ha : a ∈ tr.Y j) :
    co.united d (Singer.row j s) a = (co.slow j).tint s a := by
  by_cases f : a ∈ Set.range (co.slow j).embed
  · obtain ⟨k, rfl⟩ := f
    rw [Cast.tint, voice_apply]
    change co.united d _ (co.rows (j, k)) = _
    simp [united, Singer.row]
  rw [Cast.tint, voice_else _ _ _ f]
  by_cases h : a ∈ Set.range co.rows
  · obtain ⟨⟨i, k⟩, rfl⟩ := h
    have ne : i ≠ j := by rintro rfl; exact f ⟨k, rfl⟩
    rw [united, voice_apply, Singer.row, ite_eq_right ne]
    rfl
  rw [united, voice_else _ _ _ h]
  exact co.lead_silent _ ha

end Company

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
