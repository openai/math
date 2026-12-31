module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Copies of a row

The row object must be constructed by binary biproducts to be active; we expose
this fact also for other compatibilities. Do not assume any particular order or
parenthesization.
-/

@[expose] public section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands

noncomputable section

universe u v

namespace BiproData

variable {C : Ac} {I : Type u}

def repSingle (X : C) (I : Type u) [Nonempty I] [Subsingleton I] :
    BiproData (fun _ : I ↦ X) where
  obj := X
  incl _ := aid _
  proj _ := aid _
  diag _ := Mor.aid_seq _
  off h := (h (Subsingleton.elim _ _)).elim
  ext_out h := by simpa using h (Classical.ofNonempty)

/-- Biproduct data constructed from one copy using only reindexing and adding
a copy by binary biproduct. -/
inductive Repeat {X : C} : {I : Type u} → BiproData (fun _ : I ↦ X) → Prop
  | single (I : Type u) [Nonempty I] [Subsingleton I] : Repeat (repSingle X I)
  | option {I : Type u} [Finite I] [Nonempty I] {p : BiproData (fun _ : I ↦ X)}
      (h : Repeat p) : Repeat (option _ p)
  | reindex {I J : Type u} [Finite I] [Nonempty I] {p : BiproData (fun _ : I ↦ X)}
      (h : Repeat p) (e : J ≃ I) : Repeat (p.reindex e)

theorem Repeat.finite {X : C} {p : BiproData (fun _ : I ↦ X)} (h : p.Repeat) : Finite I := by
  cases h with
  | single | option => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm

private theorem repeat_exists (X : C) (I : Type u) [Finite I] :
    Nonempty I → ∃ p : BiproData (fun _ : I ↦ X), p.Repeat := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro hn
    let := e.nonempty
    obtain ⟨p, hp⟩ := ih inferInstance
    let := hp.finite
    exact ⟨_, hp.reindex e.symm⟩
  | h_empty => rintro ⟨⟨⟩⟩
  | @h_option I _ ih =>
    intro _
    cases isEmpty_or_nonempty I
    · exact ⟨_, .single _⟩
    · obtain ⟨p, hp⟩ := ih inferInstance
      exact ⟨_, hp.option⟩

opaque standardRep (X : C) (I : Type u) [Finite I] [Nonempty I] :
    {p : BiproData (fun _ : I ↦ X) // p.Repeat} :=
  ⟨_, (repeat_exists X I inferInstance).choose_spec⟩

theorem Repeat.active [Tensor C] [Rows C] {A : Row C}
    {p : BiproData (fun _ : I ↦ A.obj)} (h : p.Repeat) : Rows.Active A.grade p.obj := by
  induction h with
  | single => exact A.active
  | option _ ih => exact Rows.active_sum A.active ih
  | reindex _ _ ih => exact ih

private theorem Repeat.dim [Tensor C] [Rows C] (A : Row C)
    {p : BiproData (fun _ : I ↦ A.obj)} (h : p.Repeat) :
    ∀ [Fintype I], Rows.dim A.grade p.obj = Fintype.card I * A.dim := by
  induction h with
  | single I =>
    intro _
    let : Unique I := ⟨⟨Classical.ofNonempty⟩, fun _ ↦ Subsingleton.elim _ _⟩
    rw [Fintype.card_unique, Nat.cast_one, one_mul]
    rfl
  | @option I _ _ p hp ih =>
    let := Fintype.ofFinite I
    let fopt : Fintype (Option I) := inferInstance
    suffices Rows.dim A.grade (bip A.obj p.obj) = Fintype.card (Option I) * A.dim by
      intro inst
      rw [Subsingleton.elim inst fopt]
      exact this
    rw [Rows.dim_sum A.active (hp.active (A := A)), ih, Fintype.card_option,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_comm _ _
  | @reindex I _ _ _ _ _ e ih =>
    let := Fintype.ofFinite I
    intro _
    rw [Fintype.card_congr e]
    exact ih

end BiproData

namespace Row

variable {C : Ac} [Tensor C] [Rows C] (A : Row C) (I : Type u) [Finite I] [Nonempty I]

def repData : BiproData (fun _ : I ↦ A.obj) :=
  (BiproData.standardRep A.obj I).1

theorem repData_repeat : (A.repData I).Repeat :=
  (BiproData.standardRep A.obj I).2

/-- Copies of a row. Definitionally grade-preserving, with object `(A.repData I).obj`. -/
@[instance_reducible]
def reps : Row C :=
  ⟨(A.repData I).obj, A.grade, (A.repData_repeat I).active⟩

@[simp] theorem grade_reps : (A.reps I).grade = A.grade := rfl

@[simp] theorem dim_reps (I : Type u) [Fintype I] [Nonempty I] : (A.reps I).dim = Fintype.card I * A.dim :=
  (A.repData_repeat I).dim A

def repsIso : IsoA (A.reps I).obj (bipro (fun _ : I ↦ A.obj)) :=
  (A.repData I).iso

end Row

end

end OAI.NumberTheory.Langlands
