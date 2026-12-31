module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Swap

/-!
# Picking a speaker

To match all self-squeezing receipts at once by the swap law.
Choice independent of particular plates or their geometric origin.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I}


variable [Serre.Available.{0}]
variable (r : PIT.Station I) (p : Lamps M)

/-- Proposed identification with a speaker. -/
structure Choice (b : Batch M.N) where
  a : Client M
  icon : Mor (voice r p a) (house r p b)

instance (b : Batch M.N) : Nonempty (Choice r p b) :=
  ⟨⟨⟨fun _ => ∅,fun _ => 0⟩,0⟩⟩

/-- Good at width x. -/
def Choice.Valid {r p} {b : Batch M.N} (x : Qty) (g : Choice r p b) : Prop :=
  (∃ m c, Speaking r x g.a m c) ∧ Precise r x g.a ∧ Matches r x g.icon

/-- Good with matching mass. -/
def Choice.Fair {r p} {b : Batch M.N} (x : Qty) (g : Choice r p b) : Prop :=
  (∃ m c, Speaking r x g.a m c ∧ AudienceMass r b c) ∧ Precise r x g.a ∧ Matches r x g.icon

/-- Choice of speaker to match all self-squeezing plates at x. -/
def pick (x : Qty) (b : Batch M.N) : Choice r p b :=
  Classical.epsilon (Choice.Fair x)

variable {r p}

lemma Swap.picked_fair {x b} (z : Swap r p) (aud : Audience r x b) :
    (pick r p x b).Fair x := by
  obtain ⟨a,m,c,h,d,e,i,u⟩ := z.invite aud
  exact Classical.epsilon_spec (p := Choice.Fair x) ⟨⟨a,i⟩,⟨m,c,h,d⟩,e,u⟩

lemma Swap.picked {x b} (z : Swap r p) (aud : Audience r x b) :
    (pick r p x b).Valid x := by
  obtain ⟨⟨m,c,h,_⟩,e,i⟩ := z.picked_fair aud
  exact ⟨⟨m,c,h⟩,e,i⟩

omit [Serre.Available] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm.of_zero {x : Qty} {b : Batch M.N}
    (z : Swarm {r with pad := 0} x b) (pad : 0 ≤ r.pad) :
    Swarm r x b where
  white := z.white
  allowed := z.allowed
  spare := z.spare
  markers := z.markers
  width := by
    obtain ⟨y,n,hy⟩ := z.width
    refine ⟨y,⟨n.supports,n.current,n.le,?_⟩,hy⟩
    intro c ε he
    exact (n.upper c ε he).mono fun _ h =>
      h.trans (add_le_add (add_le_add le_rfl pad) le_rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
