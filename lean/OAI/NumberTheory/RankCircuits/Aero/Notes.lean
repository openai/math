module

public import OAI.NumberTheory.RankCircuits.Aero.Stamp
public import OAI.NumberTheory.RankCircuits.Config.Basic

/-! # Held notes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Config

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {P : Market S.Site L}

/-- Stamp assets of all records. -/
def notes (P : Market S.Site L) : Config S K α →+ Ledger P α where
  toFun x := (x.records.map fun r => stamp P r.site (Quotient.mk r.eqv)).sum
  map_zero' := by simp
  map_add' := by simp

@[simp] lemma notes_sensor (z : Sensor K α) : notes P (sensor z) = 0 := by simp [notes]

variable [Finite α] [Nonempty α] {x : Config S K α}

@[simp] lemma notes_record (p : S.Site) {B : Type} (f : α → B) :
    notes (K:=K) P (record p f) = stamp P p f := by
  simp [notes]
  exact stamp_congr _ (by simp [Quotient.eq])

@[simp] lemma notes_pull [Finite β] [Nonempty β] (g : β → α) (x : Config S K α) :
    notes P (pull g x) = pre g (notes P x) := by
  induction x using Config.induction_on
  all_goals simp [*, mask]

/-- Record data agreement at a site. -/
def concurs (x : Config S K α) (p : S.Site) (a b : α) :=
  ∀ r ∈ x.records, r.site = p → r.eqv.r a b

lemma notes_labels (P : Market S.Site L) (x : Config S K α) :
    ∃ X : Type, Finite X ∧ ∃ (M : Layout S.Site X) (f : α → X),
      notes P x = labels P M f ∧ ∀ s a b, M.rel s (f a) (f b) ↔ concurs x s a b := by
  induction x using Config.induction_on with
  | zero =>
    exact ⟨_,inferInstance,_,_,(map_zero _).trans labels_zero.symm,by simp [concurs]⟩
  | record p f =>
    rw [notes_record]
    exact ⟨Set.range f, inferInstance,_,_, rfl, by simp [concurs, eq_comm,Subtype.ext_iff]⟩
  | mask =>
    exact ⟨_,inferInstance,_,_,(notes_sensor _).trans labels_zero.symm,by simp [concurs,mask]⟩
  | add x y hx hy =>
    obtain ⟨X,_,M,f,e,h⟩ := hx
    obtain ⟨Y,_,N,g,e',h'⟩ := hy
    exact ⟨X × Y,inferInstance,_,_,by rw [map_add,e,e',labels_add],
      by simp [h,h',concurs,or_imp,forall_and]⟩

lemma stock_notes (x : Config S K α) : Stock (notes P x) := by
  obtain ⟨X,_,M,f,e,-⟩ := notes_labels P x
  rw [e]
  exact stock_labels ..

lemma held {B : Type} {p : S.Site} {f : α → B} (h : x.Holds p f) :
    stamp P p f ≤ notes P x := by
  obtain ⟨X,_,M,g,e,hg⟩ := notes_labels P x
  rw [e]
  exact labels_le (fun s a b he hs => Subtype.ext (h ((hg _ _ _).mp (hs ▸ he))))

lemma cost_notes (hx : x.Sep) : 0 ≤ cost (notes P x) := by
  obtain ⟨X,_,M,f,e,h⟩ := notes_labels P x
  rw [e]
  exact cost_labels_nonneg M (fun _ _ he => hx fun r hr =>
    (h _ _ _).mp (by rw [he]) r hr rfl)
