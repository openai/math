module

public import OAI.NumberTheory.Langlands.RawPP.Shows

/-!
# Operations on graphs under interpretation
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP

universe u

variable {C : Ac.{u}} {S : RawPP C} {M : Model.{u,u} S}
  {X Y Z : C} {A : S.Box X} {B : S.Box Y} {D : S.Box Z}
  {E : M.Code A} {F : M.Code B} {G : M.Code D}

namespace Model

theorem pair_mem_addGraph (r s : S.pred (bip X Y)) (x y) :
    M.mem (S.addGraph r s) (M.pair x y) ↔
    ∃ z w, M.mem r (M.pair x z) ∧ M.mem s (M.pair x w) ∧ z + w = y := by
  simp [addGraph, pp_chase, and_assoc]

theorem pair_mem_negGraph (r : S.pred (bip X Y)) (x y) :
    M.mem (S.negGraph r) (M.pair x y) ↔ M.mem r (M.pair x (-y)) := by
  simp [negGraph]

namespace Code

theorem shows_zero :
    E.Shows F (S.zeroGraph A B) (fun _ => 0) := by
  intro x y
  rw [zeroGraph, M.pair_mem_prod, E.dom, F.ker, exists_and_right]

namespace Shows

variable {r s : S.pred (bip X Y)} {f g : E.El → F.El} (h : E.Shows F r f)

include h

theorem seq {t l} (k : F.Shows G t l) :
    E.Shows G (S.seq r t) (fun u => l (f u)) := by
  intro x z
  rw [M.pair_mem_seq]
  constructor
  · rintro ⟨y,a,b⟩
    obtain ⟨u,hx,hy⟩ := (h ..).mp a
    exact ⟨_,hx,(k.iff_rep hy).mp b⟩
  · rintro ⟨u,hx,hz⟩
    obtain ⟨y,hy⟩ := F.surj (f u)
    exact ⟨_,(h.iff_rep hx).mpr hy,(k.iff_rep hy).mpr hz⟩

theorem add (k : E.Shows F s g) :
    E.Shows F (S.addGraph r s) (fun u => f u + g u) := by
  intro x y
  rw [pair_mem_addGraph]
  constructor
  · rintro ⟨z,w,a,b,rfl⟩
    obtain ⟨u,hx,hz⟩ := (h ..).mp a
    exact ⟨_,hx,F.add hz ((k.iff_rep hx).mp b)⟩
  · rintro ⟨u,hx,hy⟩
    obtain ⟨z,hz⟩ := F.surj (f u)
    have hw : F.rep (y-z) (g u) := by simpa using F.sub hy hz
    exact ⟨_,_,(h.iff_rep hx).mpr hz,(k.iff_rep hx).mpr hw,add_sub_cancel ..⟩

theorem neg :
    E.Shows F (S.negGraph r) (fun u => -f u) := by
  intro x y
  rw [pair_mem_negGraph, h]
  refine exists_congr fun u => and_congr Iff.rfl ?_
  constructor <;> intro e <;> simpa using F.neg e

end Shows

end Code

end Model

end OAI.NumberTheory.Langlands.RawPP
