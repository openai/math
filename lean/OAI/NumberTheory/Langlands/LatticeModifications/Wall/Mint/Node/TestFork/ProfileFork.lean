module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Comb

/-!
# Sifting through calibrated profiles
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.TestFork
open AG Space

variable {k : Type} [Field k] {X Z : Node k} (T : EO.Test X.gd X.cap)

abbrev venue : Node k :=
  ⟨_,GD.discrete T.space,T.locus,T.closed X.closed,fun _ => Iff.rfl⟩

abbrev back := GD.pairToDiscrete T.cover
abbrev hall := (venue T).over (back T)

abbrev see : (hall T).Map X := ⟨_,T.map,T.cart.symm.subset⟩
abbrev floorMap : (hall T).Map (venue T) := (venue T).fromOver (back T)

/-- The diagram to X through the profile commutes (with a preferred
lift to the test's presentation on this roof-domain). -/
def Square (u : Z.Map X) (r : Z.Roof (venue T)) :=
  ∃ f : r.domain.Map (hall T),
    (r.forget.trans u).Agrees (f.trans (see T)) ∧
    r.leg.Agrees (f.trans (floorMap T))

variable [WK.StackAPI k]

lemma pull {u : Z.Map X} {r : Z.Roof (venue T)}
    (sq : Square T u r) (x : X.K) :
    u.kPull x = r.kPull (T.kDiscrete x) := by
  obtain ⟨f,a,b⟩ := sq
  have e : (floorMap T).kPull (T.kDiscrete x) = (see T).kPull x := T.pull_kDiscrete x
  refine r.kEquiv.injective ?_
  change r.forget.kPull _ = r.forget.kPull _
  rw [r.kPull_spec,← Map.kPull_trans,a.kPull_eq,b.kPull_eq,Map.kPull_trans,Map.kPull_trans,e]

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
  {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k]

/-- When x hits precisely the desired operation in that profile.
Any representative there with that j-part (and any other grades)
combs to this pull of x. -/
lemma calibrated [Zariski T.space]
    (cal : EO.Calibrated (venue T).gd T.locus)
    (fr : Sifting k p) (j : ℕ) (x : X.K) (w : (venue T).K)
    (eq : EO.eval T (EO.charge x) =
      (AG.charge (locus.incl _) _ (WK.forget w)).part j) :
    Comb p j (X := venue T) w (T.kDiscrete x) := by
  have e : EO.op (EO.charge (T.kDiscrete x)) = EO.eval T (EO.charge x) :=
    (EO.op_charge (venue T).closed _).trans (EO.eval_charge X.closed T x).symm
  refine (fr.finite j w (cal.finiteParts _)).mono fun _ g =>
    cal.bijective.1 (g.trans (EO.bijective_op_discrete.1 ?_))
  rw [e,eq, ← EO.op_charge (venue T).closed]
  exact EO.eval_part (venue T).closed _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.TestFork
