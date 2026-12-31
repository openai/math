module

public import OAI.NumberTheory.Langlands.SmRep.Defs

/-!
# Finite length

Here are the predicates/operations; proofs in Length. `IsSubquotient π σ`
means "π is a subquotient of σ".
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- `π.IsSubquotient σ` means that π is a subquotient of σ. -/
def IsSubquotient (π σ : SmRep G) : Prop :=
  ∃ (V : SmRep G) (i : V.Hom σ) (p : V.Hom π), Function.Injective i ∧ Function.Surjective p

inductive HasFactors : SmRep G → Multiset (Irr G) → Prop where
  | zero {π : SmRep G} (h : Subsingleton π) : HasFactors π 0
  | one {π : SmRep G} {x : Irr G} (h : π.IsIso x.out) : HasFactors π {x}
  | ses {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ} {m n}
      (h : SES i p) (hπ : HasFactors π m) (hτ : HasFactors τ n) :
      HasFactors σ (m + n)

def FiniteLength (π : SmRep G) : Prop := ∃ m, π.HasFactors m

open scoped Classical in
def factors (π : SmRep G) : Multiset (Irr G) :=
  if h : π.FiniteLength then h.choose else 0

end OAI.NumberTheory.Langlands.SmRep
