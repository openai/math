module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.AG.RowsAPI
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Cup.Slim

/-!
# Valuation rows exist over each top point
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Fertile

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {d : ℕ}

variable (h : M.Fertile d)
include h

lemma inj : Function.Injective (ptMap M.spIncl) :=
  h.closed.pt.injective

lemma le_iff {x y} : ptMap M.spIncl x ≤ ptMap M.spIncl y ↔ x ≤ y :=
  h.closed.pt.isInducing.specializes_iff

lemma root {x} (hx : HasDim x (O.fdim d)) : M.param.RootPoint (ptMap M.spIncl x) := by
  unfold Parameter.RootPoint
  rw [← h.range]
  refine ⟨⟨_,rfl⟩, ?_⟩
  rintro _ ⟨y,rfl⟩ e
  exact h.le_iff.mpr (Cup.top_min h.spdim hx (h.le_iff.mp e))

lemma port_mem (x) : x ∈ Cup.port M.special.gd := by rw [h.port]; trivial

lemma port_list (ls : List (EPicR M.special.gd)) : ∀ x ∈ ls, x ∈ Cup.port M.special.gd :=
  fun _ _ => h.port_mem _

lemma row_valid [ChartDimAPI R.k] [RowsAPI R.k] : (M.rowTable d).Valid d := by
  let X := {x : M.special.space.Pt // HasDim x (O.fdim d)}
  have : Finite X := h.stage.charted.finite_hasDim h.spdim
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin X
  choose a ha using fun x : X => (h.root x.2).touch h.chart h.normal h.good.dense
  refine Classical.epsilon_spec (p := fun t : M.RowTable => t.Valid d) ?_
  refine ⟨⟨n,a ∘ e.symm,fun i => (e.symm i).val⟩, fun i => (ha _).symm, fun i => (e.symm i).2, ?_⟩
  intro x hx
  exact ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply _),
    fun i hi => e.symm_apply_eq.mp (Subtype.ext hi)⟩

lemma row_covers (ht : (M.rowTable d).Valid d) (x) (hx : HasDim x (O.fdim d)) :
    ∃! i, ptMap M.spIncl x = ((M.rowTable d).row i).center := by
  obtain ⟨i,hi,u⟩ := ht.covers x hx
  exact ⟨i,hi ▸ ht.center i, fun j e => u j (h.inj ((ht.center j).trans e.symm))⟩

end Farm.Fertile
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
