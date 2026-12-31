module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract

/-! # Sibling: action of bonus arrows in any mode aligned to the direct action -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {m : Seal.Mode} {e : P.Extension}


section
variable (P m)

abbrev earned (i : P.V) : (P.A.sec m).C.Obj := (P.A.gen m).obj (P.key i)

abbrev due {i j} (f : P.Old i j) : P.earned m i ⟶ P.earned m j :=
  (P.A.gen m).map (P.horizon f)

structure Sibling (e : P.Extension) where
  /-- Action of bonus arrows in this mode. -/
  arrow {i j} : P.Edge i j → (P.earned m i ⟶ P.earned m j)
  /-- Action anchored by old denominators and numerators exactly as in direct mode.
  (These exist by Accounted.) -/
  aligned {i j k} (f : P.Edge i j) (d : P.Old j k) (n : P.Old i k) :
    IsIso (P.old d) → e.bonus f ≫ P.old d = P.old n →
    IsIso (P.due m d) ∧ arrow f ≫ P.due m d = P.due m n

end

namespace Sibling

variable (s : P.Sibling m e)

abbrev seeds : P.seed.Rep (P.A.sec m).C.Obj := ⟨P.earned m, s.arrow⟩

abbrev direct (e : P.Extension) : P.Sibling .direct e :=
  ⟨e.bonus,fun _ _ _ a b => ⟨a,b⟩⟩


omit [Serre.Available] in
private theorem cancel {C : Type} [Category C] {x y z : C}
    {f : y ⟶ z} (_ : IsIso f) {g h : x ⟶ y}
    (e : g ≫ f = h ≫ f) : g = h := (cancel_mono f).mp e

theorem subsingleton (h : e.Accounted) : Subsingleton (P.Sibling m e) := by
  constructor
  intro s t
  obtain ⟨s,s'⟩ := s; obtain ⟨t,t'⟩ := t
  congr
  funext i j f
  obtain ⟨_,d,n,a,_,b⟩ := h.denom f
  obtain ⟨iso,r⟩ := s' f d n a b
  exact cancel iso (r.trans (t' f d n a b).2.symm)

end Sibling
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
