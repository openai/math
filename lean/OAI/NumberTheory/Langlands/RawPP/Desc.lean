module

public import OAI.NumberTheory.Langlands.RawPP.Graph.Algebra

/-!
# Wire maps inducing maps on boxes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

open scoped Ac

universe u

variable {C : Ac.{u}} {X Y : C}

/-- Respecting both endpoints; criterion for descent. -/
structure Box.Respects {S : RawPP C} (A : S.Box X) (B : S.Box Y)
    (f : Mor X Y) : Prop where
  lo : A.lo ≤ S.pre f B.lo
  hi : A.hi ≤ S.pre f B.hi

variable {S : PP C} {M : Model.{u,u} S.toRawPP}
  {Z : C} {A : S.Box X} {B : S.Box Y} {D : S.Box Z}
  {E : M.Code A} {F : M.Code B} {f : Mor X Y}

theorem Model.pair_mem_descGraph (x y) :
    M.mem (S.descGraph f A B) (M.pair x y) ↔
      M.mem A.hi x ∧ M.mem B.lo (M.act f x - y) := by
  simp [descGraph]

namespace Box.Respects

variable (h : A.Respects B f)

theorem refl (A : S.Box X) : A.Respects A (aid X) :=
  ⟨by simp [pp_chase], by simp [pp_chase]⟩

theorem whole (f : Mor X Y) : (S.whole X).Respects (S.whole Y) f :=
  ⟨bot_le, by simp [RawPP.whole, pp_chase]⟩

include h

theorem maps : S.Maps A B (S.descGraph f A B) where
  dom := (S.eq_iff ..).mpr fun x => by
    simp [S.model.mem_dom, Model.pair_mem_descGraph]
    exact fun _ => ⟨S.model.act f x, by simp⟩
  ran := (S.le_iff ..).mpr fun y hy => by
    obtain ⟨x,e⟩ := (S.model.mem_ran ..).mp hy
    obtain ⟨hx,hxy⟩ := (Model.pair_mem_descGraph ..).mp e
    have : S.model.mem B.hi (S.model.act f x) := (S.model.mem_pre ..).mp (S.model.mono h.hi hx)
    simpa using S.model.sub_mem this (S.model.mono B.le hxy)
  ker := (S.le_iff ..).mpr fun x hx => by
    rw [S.model.mem_ker, Model.pair_mem_descGraph, sub_zero]
    exact ⟨S.model.mono A.le hx, (S.model.mem_pre ..).mp (S.model.mono h.lo hx)⟩
  mulVal := (S.eq_iff ..).mpr fun y => by simp [Model.pair_mem_descGraph]

/-- Graph descended from a wire map. -/
def graph : S.Graph A B := ⟨_,h.maps⟩

/-- Compute on representatives. -/
theorem rep_act {x u} (hx : E.rep x u) :
    F.rep (M.act f x) (h.graph.act E F u) := by
  rw [← (h.graph.shows E F).iff_rep hx]
  change M.mem (S.descGraph f A B) _
  simp [Model.pair_mem_descGraph, E.hi hx]

end Box.Respects

namespace Graph

/-- Identity graph. -/
protected def id (A : S.Box X) : S.Graph A A := (Box.Respects.refl A).graph

@[simp] theorem id_act (u : E.El) : (Graph.id A).act E E u = u := by
  obtain ⟨x,hx⟩ := E.surj u
  apply E.unique _ hx
  simpa [Graph.id] using ((Box.Respects.refl A).rep_act (F := E) hx)

local notation "c₀" => S.model.code

theorem id_seq (r : S.Graph A B) : (Graph.id A).seq r = r :=
  ext_act (c₀ A) (c₀ B) fun _ => by rw [seq_act _ _ (c₀ A), id_act]

theorem seq_id (r : S.Graph A B) : r.seq (Graph.id B) = r :=
  ext_act (c₀ A) (c₀ B) fun _ => by rw [seq_act _ _ (c₀ B), id_act]

/-- That f acts as this graph, tested at canonical codes. -/
def Lift (r : S.Graph A B) (f : Mor X Y) : Prop :=
  ∀ ⦃x u⦄, (c₀ A).rep x u →
    (c₀ B).rep (S.model.act f x) (r.act (c₀ A) (c₀ B) u)

namespace Lift

variable {r s : S.Graph A B}

theorem eq (h : r.Lift f) {g} (k : s.Lift g) (e : f = g) : r = s := by
  cases e
  refine ext_act (c₀ A) (c₀ B) fun u => ?_
  obtain ⟨_,hx⟩ := (c₀ A).surj u
  exact (c₀ B).unique (h hx) (k hx)

theorem id : (Graph.id A).Lift (aid X) := by
  intros x u hx
  simpa

theorem zero : (0 : S.Graph A B).Lift 0 := by
  intros x u hx
  simpa using (c₀ B).zero

theorem add (h : r.Lift f) {g} (k : s.Lift g) : (r+s).Lift (f+g) := by
  intros x u hx
  simpa using (c₀ B).add (h hx) (k hx)

theorem seq (h : r.Lift f) {t : S.Graph B D} {g} (k : t.Lift g) :
    (r.seq t).Lift (f ≫ₐ g) := by
  intros x u hx
  rw [seq_act _ _ (c₀ B), S.model.act_seq]
  exact k (h hx)

end Lift

end Graph

theorem Box.Respects.lift (h : A.Respects B f) : h.graph.Lift f :=
  fun _ _ hx => h.rep_act hx

end OAI.NumberTheory.Langlands.RawPP
