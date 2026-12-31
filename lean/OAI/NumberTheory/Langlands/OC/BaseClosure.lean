module

public import OAI.NumberTheory.Langlands.OC.BaseAPI
import OAI.NumberTheory.Langlands.OC.Data.Good.Designate
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Ordinary bases
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {R : Arith} {F : LField} {d : Data s R} (h : d.Good F)
variable {A B C A' B' : Wire s}

private lemma incl_scalar (hd : d.Full) {E : LField} (le : F ≤ E) (x : F) :
    d.map .one .one (.scalar fun _ ↦ LField.incl le x) =
      d.map .one .one (.scalar fun _ ↦ x) :=
  hd.incl le (Mat.budget_scalar_const s x).admissible

private lemma scalar_exists (hd : d.Full) (a : AlgClosure ℚ) :
    ∃ f, ∀ F : LField, ∀ x : F, F.emb x = a →
      d.map .one .one (.scalar fun _ ↦ x) = R.unit.map R.unit f := by
  by_cases k : ∃ (F : LField) (x : F), F.emb x = a
  swap
  · exact ⟨0,fun E y hy ↦ (k ⟨E,y,hy⟩).elim⟩
  obtain ⟨F,x,rfl⟩ := k
  obtain ⟨f,hf⟩ := (hd.good F).integral .one .one (Mat.budget_scalar_const s x)
  refine ⟨f,fun E y hy ↦ Eq.trans ?_ hf.symm⟩
  have l : E ≤ E ⊔ F := le_sup_left
  have r : F ≤ E ⊔ F := le_sup_right
  have eq : LField.incl l y = LField.incl r x := (E ⊔ F).emb.injective (by simpa)
  rw [← incl_scalar hd l,← incl_scalar hd r,eq]

open Divisor

theorem baseAPI : BaseAPI where
  regular := by
    intro B hb
    obtain ⟨s,⟨r⟩⟩ := hb
    constructor
    · intro F u v hne
      exact (r.good F).coprime_paths hne (r.path u) (r.path v)
    · intro F E le v a ha
      change (B.place E v).twist a ≤ (B.place F _).twist a
      rw [← r.path,← r.path,← r.full.pull le]
      apply (r.good E).twistLaw.mono
      unfold Divisor.pull
      exact (single_le v ((map_nonneg _).mpr ((single_nonneg _).mpr ha))).mpr (by simp)
    · intro F v
      exact (r.good F).weight_path (r.path v)
  designate := by
    intro s R d hd
    choose c hc using scalar_exists hd
    refine ⟨fun F ↦ (hd.good F).place,c,⟨d,hd,?_,?_⟩,rfl⟩
    · exact fun v t ↦ ((hd.good _).place_twist v t).symm
    · exact fun x ↦ hc _ _ x rfl
  many := by
    intro s R d F h
    let v := Infinite.natEmbedding (Place F)
    exact ⟨fun n ↦ h.place (v n),fun _ _ hne ↦ h.place_coprime (v.injective.ne hne)⟩

end OAI.NumberTheory.Langlands.OC
