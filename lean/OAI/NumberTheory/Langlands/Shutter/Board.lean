module

public import OAI.NumberTheory.Langlands.Shutter.Complete

/-! Independent panels (mutually compatible across panels only). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Shutter

variable {C : Ac} [Abel C] {X : C}

/-- Panel specified by its invariant cuts. -/
structure Panel (X : C) where
  fixed : Sb X → Prop

namespace Panel

def allows (p : Panel X) (a : Shutter X) := ∀ U, p.fixed U → a.Keeps U

def both (p q : Panel X) : Panel X := ⟨fun U => p.fixed U ∧ q.fixed U⟩

variable {p : Panel X} {a b : Shutter X}

lemma allows.compl (h : p.allows a) : p.allows aᶜ := fun U hu => (h U hu).compl

lemma allows_both (ha : p.allows a) (hb : p.allows b) (h : a.Compat b) :
    p.allows h.both := fun U hu => h.both_keeps (ha U hu) (hb U hu)

abbrev Ticket (p : Panel X) := {a // p.allows a}

end Panel

variable {ι : Type*} {p : ι → Panel X}

def Across (p : ι → Panel X) :=
  ∀ ⦃i j⦄, i ≠ j → ∀ ⦃a b⦄, (p i).allows a → (p j).allows b → a.Compat b

abbrev Hand (p : ι → Panel X) := ∀ i, (p i).Ticket

lemma Across.cohere (h : Across p) (d : Hand p) : Cohere (fun i => (d i).1) := by
  intro i j
  by_cases e : i = j
  · cases e; exact compat_self _
  exact h e (d i).2 (d j).2

variable [Measured C] [LengthComplete C] {U V : Sb X}

def cell (d : Hand p) (U : Sb X) := (⨅ i, (d i).1.lit) ⊓ U

lemma cell_le (d : Hand p) (U i) : cell d U ≤ (d i).1.lit :=
  inf_le_left.trans (iInf_le _ i)

lemma cell_le_base (d : Hand p) (U) : cell d U ≤ U := inf_le_right

lemma le_cell {d : Hand p} (h : ∀ i, V ≤ (d i).1.lit) (k : V ≤ U) :
    V ≤ cell d U := le_inf (le_iInf h) k

def Fixed (p : ι → Panel X) (U : Sb X) := ∀ i, (p i).fixed U

namespace Across
variable (h : Across p)

omit [Measured C] [LengthComplete C] in
lemma omit_cohere (h : Across p) (d : Hand p) (i : ι) :
    Cohere (fun j : {j // j ≠ i} => (d j).1) :=
  fun _ _ => h.cohere d _ _

def others (d : Hand p) (i : ι) := (h.omit_cohere d i).meet

lemma others_compat (d : Hand p) (i : ι) {a} (ha : (p i).allows a) :
    (h.others d i).Compat a :=
  (h.omit_cohere d i).meet_compat fun j => h j.2 (d _).2 ha

lemma others_cast (d e : Hand p) (i : ι) (hu : Fixed p U)
    (he : ∀ j, j ≠ i → d j = e j) :
    (h.others d i).castOn ((e i).1.lit ⊓ U) = cell e U := by
  have k : (h.others d i).Keeps U :=
    (h.omit_cohere d i).meet_keeps fun j => (d j).2 U (hu _)
  rw [((h.others_compat d i (e i).2).1.inf k).cast_eq]
  simp only [others,Cohere.meet_lit]
  apply le_antisymm
  · refine le_cell (fun j => ?_) (inf_le_right.trans inf_le_right)
    by_cases hj : j = i
    · exact hj ▸ inf_le_right.trans inf_le_left
    rw [← he j hj]
    exact inf_le_left.trans (iInf_le (fun j : {j // j ≠ i} => (d j).1.lit) ⟨j,hj⟩)
  · refine le_inf (le_iInf fun j => ?_) (le_inf (cell_le ..) (cell_le_base ..))
    rw [he j j.2]
    exact cell_le ..

lemma test (d : Hand p) (i : ι) {e : Hand p} (hu : Fixed p U)
    (he : ∀ j, j ≠ i → d j = e j) :
    cell e U ≤ V ↔ (e i).1.lit ⊓ U ≤ (h.others d i).iris.pull V :=
  (h.others_cast d e i hu he) ▸ Mor.push_le_iff

/-- Criterion reducing a cell inclusion to a family of independent choices. -/
lemma tensor [Finite ι] (h : Across p) (hu : Fixed p U) (d : Hand p)
    {κ : ι → Type*} (f : ∀ i, κ i → (p i).Ticket)
    (each : ∀ i W, (∀ x, (f i x).1.lit ⊓ U ≤ W) → (d i).1.lit ⊓ U ≤ W)
    (all : ∀ x : ∀ i, κ i, cell (fun i => f i (x i)) U ≤ V) :
    cell d U ≤ V := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) (e : Hand p),
      (∀ i ∈ s, e i = d i) → (∀ i ∉ s, ∃ x, f i x = e i) → cell e U ≤ V by
    exact this Finset.univ d (by simp) (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro e _ k
    choose x hx using fun i => k i (by simp)
    rw [← funext hx]
    exact all x
  | insert i s hi ih =>
    intro e old new
    rw [h.test e i hu (fun _ _ => rfl)]
    conv_lhs => rw [old i (by simp)]
    apply each
    intro x
    let e' : Hand p := Function.update e i (f i x)
    have same j (hj : j ≠ i) : e j = e' j := by simp [e', hj]
    have here : f i x = e' i := by simp [e']
    rw [here, ← h.test e i hu same]
    apply ih
    · intro j hj
      rw [← same j (by rintro rfl; contradiction), old j (Finset.mem_insert_of_mem hj)]
    · intro j hj
      by_cases k : j = i
      · cases k; exact ⟨x,here⟩
      rw [← same j k]
      exact new j (by simp [k,hj])

end OAI.NumberTheory.Langlands.Shutter.Across
