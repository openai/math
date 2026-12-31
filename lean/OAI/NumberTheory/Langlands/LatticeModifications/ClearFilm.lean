module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission

/-!
# Included seeds compose up to eventual equality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory DG PIT Supply Filter

variable {I : Type}

namespace PIT

variable {M : Machine I} {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C : Type*} [Category* C]

/-- Representation doesn't distinguish eventual-equal-edge seeds. -/
def Grove.Clear (g : Grove M) (P : (g.seeds eff).Rep C) :=
  ∀ {x y} (e e' : (g.seeds eff).edge x y),
    (∀ᶠ i in g.hedge.st.U.f, (g.shoot eff e).val i = (g.shoot eff e').val i) → P.map e = P.map e'

namespace Hedge.Includes

variable {R S : M.Revision}
variable {h : Hedge M} {k : Hedge (M.revise R)} {l : Hedge (M.revise S)}
variable (u : h.Includes k)
variable (v : k.Includes (M := M.revise R) (R := S) l)

theorem seeds_trans {x y} (e : (h.grove.seeds eff).edge x y) :
    ∀ᶠ i in l.st.U.f, (l.grove.shoot eff ((v.seeds eff).map ((u.seeds eff).map e))).val i =
    (l.grove.shoot eff (((u.trans v).seeds eff).map e)).val i := by
  cases e with
  | vertical => exact .of_forall fun _ => rfl
  | @horizontal a b f d =>
    rw [← v.filter]
    have m := v.twin (u.grown a.property) (u.grown b.property) (f.shoot.clone R)
    rw [← u.filter] at m ⊢
    filter_upwards [u.twin a.property b.property f.shoot, m] with i z w
    exact (z.trans w).clone_eq.symm


theorem pre_pre {P : (l.grove.seeds eff).Rep C} (c : l.grove.Clear P) :
    (P.pre (v.seeds eff)).pre (u.seeds eff) = P.pre ((u.trans v).seeds eff) := by
  change Graph.Rep.mk _ _ = Graph.Rep.mk _ _
  congr 1
  funext x y e
  exact c _ _ (u.seeds_trans v e)

end Hedge.Includes
end PIT

namespace Theme.Show

variable {S : Theme I} {U : UFrame I}
variable {x : S.Show U} {c : Seal.Mode} {F : Face} {m : S.Records}

theorem lights (r : (x.scene F m).Ready)
    (s : (x.venue c F m).Staffed)
    (g : (x.bill F m).grove.Clear ((x.scene F m).gen c)) :
    x.Lights c F m where
  ready := r
  staffed := s
  cast_pre D j _ _ u v := by
    have w : x.Includes D j F m := u.trans v
    rw [x.cast_eq c v,x.cast_eq c w]
    refine ⟨eqToIso ?_⟩
    exact u.pre_pre v g

end Theme.Show

end OAI.NumberTheory.Langlands.LatticeModifications
