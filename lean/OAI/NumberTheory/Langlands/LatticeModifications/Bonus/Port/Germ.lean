module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Extension.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.Gaps

/-! # Cutting the seed quiver to representatives of viewer germs -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {m : Seal.Mode} {e : P.Extension}

open Licence Filter

variable (P)

abbrev Gap (i j : P.V) :=
  ∀ᶠ k in P.U.f, i.val.w k ⊆ j.val.w k

/-- No arrow generators unless the words are nested. For nested words,
exactly one arrow generator per viewer germ of an eligible edge. -/
structure Thin (l : Listens P.seed) : Prop where
  gap {i j} (f : P.Edge i j) : l.atEdge f → P.Gap i j
  rep {i j} (h : P.Gap i j) (f : P.Edge i j) :
    ∃! g : P.Edge i j, l.atEdge g ∧ P.Same f.shoot g.shoot

theorem exists_thin : ∃ l, P.Thin l := by
  let r (i j) : Setoid (P.Edge i j) :=
    ⟨fun f g => P.Same f.shoot g.shoot, fun _ => .of_forall (fun _ => rfl),
      fun h => h.mono fun _ x => x.symm,
      fun a b => (a.and b).mono fun _ x => x.1.trans x.2⟩
  let mk {i j} := Quotient.mk (r i j)
  have rt {i j} (x : Quotient (r i j)) : mk x.out = x := Quotient.out_eq _
  refine ⟨⟨fun {i j} f => P.Gap i j ∧ (mk f).out = f⟩, fun _ h => h.1,?_⟩
  intro i j h f
  refine ⟨(mk f).out,⟨⟨h, congrArg _ (rt _)⟩,Quotient.exact (rt _).symm⟩,?_⟩
  intro g a
  exact a.1.2.symm.trans (congrArg _ (Quotient.sound a.2).symm)


/-- Viewer germ trivial outside nested words.
E.g. via `PIT.Shoot.outside` for graders concentrated in word degrees. -/
def Clipped : Prop :=
  ∀ {i j} (f : P.Shot i j), ¬ P.Gap i j → P.Same f 0

/-- Criterion: eventually grading supported on word degrees. -/
theorem clipped_of_grade
    (h : ∀ᶠ i in P.U.f, ∃ k, (P.M.R i).On k) : P.Clipped := by
  intro i j f n
  filter_upwards [Shoot.outside f h n] with m hm
  rw [hm]

/-- Restrict any edge-pruning choice to trimmed vertex set. -/
abbrev trimListens (l : Listens P.seed) (q) : Listens (P.trim q) :=
  ⟨fun f => l.atEdge f⟩

variable {P} {l : Listens P.seed} {s : ℕ → ℕ}

/-- Thus the Elastic conclusions apply even to this thinned seed quiver. -/
theorem Thin.hears (t : P.Thin l) (a : P.Clipped)
    (h : e.Accounted) (w : Extension.Full P e s)
    (z : P.Sibling m e) :
    l.Hears z.seeds ∧
      ∀ q, (P.trimListens l q).Hears (z.seeds.pre (P.trimMap q)) := by
  suffices r : l.Hears z.seeds from ⟨r,fun _ _ _ f => r f⟩
  intro i j f
  by_cases g : P.Gap i j
  · obtain ⟨k,⟨u,b⟩,_⟩ := t.rep g f
    exact .inr ⟨k,u,w.agree z (h.agree f k b)⟩
  exact .inl (w.zero z (h.zero f (a _ g)))

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
