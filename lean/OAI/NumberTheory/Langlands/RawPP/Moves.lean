module

public import OAI.NumberTheory.Langlands.RawPP.Desc

/-!
# Maps between boxes
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP

universe u

variable {C : Ac.{u}} {S : PP C} {M : Model.{u,u} S.toRawPP}
  {X Y Z : C} {A : S.Box X} {B : S.Box Y} {D : S.Box Z}
  {E : M.Code A} {F : M.Code B} {G : M.Code D}

/-- Move a box upward along a chain, retaining the overlap as range. -/
theorem Box.move {A B : S.Box X} (h : A.lo ≤ B.lo) (k : B.lo ≤ A.hi) (l : A.hi ≤ B.hi) :
    ∃ r : S.Graph A B, S.ker r.rel = B.lo ∧ S.ran r.rel = A.hi := by
  have id : A.Respects B (aid X) := by
    constructor
    · simpa [pp_chase] using h
    · simpa [pp_chase] using l
  refine ⟨id.graph, ?_, ?_⟩
  · rw [S.eq_iff]
    intro x
    change S.model.mem (S.ker (S.descGraph _ _ _)) _ ↔ _
    rw [S.model.mem_ker, Model.pair_mem_descGraph, S.model.act_aid, sub_zero]
    exact and_iff_right_of_imp (S.model.mono k)
  · rw [S.eq_iff]
    intro y
    change S.model.mem (S.ran (S.descGraph _ _ _)) _ ↔ _
    simp only [S.model.mem_ran, Model.pair_mem_descGraph, S.model.act_aid]
    constructor
    · rintro ⟨x,hx,he⟩
      simpa using S.model.sub_mem hx (S.model.mono k he)
    · exact fun hy => ⟨y,hy,by simp⟩

namespace Graph

variable (r : S.Graph A B)

theorem ker_le : S.ker r.rel ≤ A.hi := by
  rw [← r.maps.dom, S.le_iff]
  simp only [S.model.mem_ker, S.model.mem_dom]
  exact fun _ h => ⟨_,h⟩

theorem le_ran : B.lo ≤ S.ran r.rel := by
  rw [← r.maps.mulVal, S.le_iff]
  simp only [S.model.mem_mulVal, S.model.mem_ran]
  exact fun _ h => ⟨_,h⟩

theorem hasKer :
    ∃ (K : S.Box X) (i : S.Graph K A), S.ker i.rel = K.lo ∧ S.ker r.rel = S.ran i.rel := by
  let K : S.Box X := ⟨_,_,r.maps.ker⟩
  obtain ⟨i,ki,ri⟩ := Box.move (A := K) (B := A) le_rfl K.le r.ker_le
  exact ⟨K,i,ki,ri.symm⟩

theorem hasCoker :
    ∃ (K : S.Box Y) (p : S.Graph B K), S.ran p.rel = K.hi ∧ S.ker p.rel = S.ran r.rel := by
  let K : S.Box Y := ⟨_,_,r.maps.ran⟩
  obtain ⟨p,kp,rp⟩ := Box.move (A := B) (B := K) r.le_ran K.le le_rfl
  exact ⟨K,p,rp,kp⟩

theorem exists_inverse (E : M.Code A) (F : M.Code B)
    (bij : Function.Bijective (r.act E F)) :
    ∃ s : S.Graph B A, r.seq s = Graph.id A ∧ s.seq r = Graph.id B := by
  let e := Equiv.ofBijective (r.act E F) bij
  have k : F.Shows E (S.rev r.rel) e.symm := by
    intro y x
    rw [M.pair_mem_rev, r.shows E F]
    change (∃ u, E.rep x u ∧ F.rep y (e u)) ↔ _
    exact ⟨fun ⟨u,hx,hy⟩ => ⟨e u,hy,by simpa⟩, fun ⟨v,hy,hx⟩ => ⟨e.symm v,hx,by simpa⟩⟩
  let s : S.Graph B A := ⟨_,k.maps⟩
  have es : s.act F E = e.symm := (s.shows F E).unique_fun k
  refine ⟨s, ext_act E E fun u => ?_, ext_act F F fun v => ?_⟩
  · rw [seq_act _ _ F, es, id_act]
    exact e.symm_apply_apply _
  · rw [seq_act _ _ E, es, id_act]
    exact e.apply_symm_apply _

end Graph
end OAI.NumberTheory.Langlands.RawPP
