module

public import OAI.NumberTheory.Langlands.ULPlan.Total
public import OAI.NumberTheory.Langlands.ULPlan.Sub

/-!
# Subobjects, with fallback
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable (X : ∀ i, C i)

open Classical in
def totalSub (s : ∀ i, Sb (X i)) : Sb (P.totalObj X) :=
  if h : P.ok X then (P.totalIso X h).hom.pull (P.sub (P.obj X h) s) else ⊥

lemma totalSub_eq (h : P.ok X) (s : ∀ i, Sb (X i)) :
    P.totalSub X s = (P.totalIso X h).inv.push (P.sub (P.obj X h) s) := by
  rw [totalSub, dite_eq_left h, IsoA.pull_eq_push]

lemma totalSub_hom (h : P.ok X) (s : ∀ i, Sb (X i)) :
    (P.totalIso X h).hom.push (P.totalSub X s) = P.sub (P.obj X h) s := by
  rw [P.totalSub_eq X h, ← Mor.seq_push]
  simp

lemma sub_total_subsingleton (h : ¬ P.ok X) : Subsingleton (Sb (P.totalObj X)) := by
  rw [totalObj, dite_eq_right h]
  refine ⟨fun a b => ?_⟩
  rw [← Mor.aid_push a, ← Mor.aid_push b, Mor.aid_zero, Mor.zero_push, Mor.zero_push]

@[simp] theorem totalSub_top : P.totalSub X (fun _ => ⊤) = ⊤ := by
  by_cases h : P.ok X
  · rw [P.totalSub_eq X h, P.sub_top, Mor.push_top, (P.totalIso X h).inv_epic.range]
  · exact (P.sub_total_subsingleton X h).elim ..

@[simp] theorem totalSub_bot : P.totalSub X (fun _ => ⊥) = ⊥ := by
  by_cases h : P.ok X
  · rw [P.totalSub_eq X h, P.sub_bot, Mor.push_bot]
  · exact (P.sub_total_subsingleton X h).elim ..

theorem totalSub_inf (s t : ∀ i, Sb (X i)) :
    P.totalSub X (fun i => s i ⊓ t i) = P.totalSub X s ⊓ P.totalSub X t := by
  by_cases h : P.ok X
  · simp only [P.totalSub_eq X h, P.sub_inf, (P.totalIso X h).inv_monic.push_inf]
  · exact (P.sub_total_subsingleton X h).elim ..

theorem totalSub_sup (s t : ∀ i, Sb (X i)) :
    P.totalSub X (fun i => s i ⊔ t i) = P.totalSub X s ⊔ P.totalSub X t := by
  by_cases h : P.ok X
  · simp only [P.totalSub_eq X h, P.sub_sup, Mor.push_sup]
  · exact (P.sub_total_subsingleton X h).elim ..

theorem totalSub_surjective : Function.Surjective (P.totalSub X) := by
  intro s
  by_cases h : P.ok X
  · obtain ⟨t, ht⟩ := P.sub_surjective _ ((P.totalIso X h).hom.push s)
    exact ⟨t, (P.totalIso X h).hom_monic.push_injective ((P.totalSub_hom X h t).trans ht)⟩
  · exact ⟨fun _ => ⊤, (P.sub_total_subsingleton X h).elim ..⟩

variable (Y : ∀ i, C i)

theorem totalSub_push (a : P.ok X) (b : P.ok Y) (f : ∀ i, Mor (X i) (Y i))
    (s : ∀ i, Sb (X i)) :
    P.totalSub Y (fun i => (f i).push (s i)) =
      (P.totalMap X Y f).push (P.totalSub X s) := by
  apply (P.totalIso Y b).hom_monic.push_injective
  rw [totalSub_hom, ← Mor.seq_push, P.totalMap_hom X Y a b, Mor.seq_push,
    totalSub_hom]
  exact P.sub_push (P.obj X a) (P.obj Y b) f s

theorem totalSub_pull (a : P.ok X) (b : P.ok Y) (f : ∀ i, Mor (X i) (Y i))
    (s : ∀ i, Sb (Y i)) :
    P.totalSub X (fun i => (f i).pull (s i)) =
      (P.totalMap X Y f).pull (P.totalSub Y s) := by
  rw [P.totalSub_eq X a, P.totalSub_eq Y b, ← IsoA.pull_eq_push,
    ← IsoA.pull_eq_push, ← Mor.seq_pull, P.totalMap_hom X Y a b, Mor.seq_pull]
  exact congrArg _ (P.sub_pull (P.obj X a) (P.obj Y b) f s)

end OAI.NumberTheory.Langlands.ULPlan
