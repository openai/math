module

public import OAI.NumberTheory.Langlands.Subtotal
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# Level policy

Paper 5. `subtotal K S` in this code is the **maximal** choice,
by which we mean the quotient killing inertia away from S,
i.e. using the smallest kernel.
However in the manuscript the **permitted** subtotals have a
specific form (Lie + conductor), not necessarily this one.

Use a system of candidate kernels (`LevelPolicy`) agreeing for all
donors. Later, we'll want this choice both to be cofinal by increasing S
and to match permitted subtotals starting with some finite set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Evaluators K]

class LevelPolicy where
  group : Finset Nat.Primes → Subgroup K
  normal S : (group S).Normal
  closed S : IsClosed (group S : Set K)
  good S : subtotal K S ≤ group S
  antitone : Antitone group

variable [LevelPolicy K]

def policyLevel : Finset Nat.Primes → Subgroup K := LevelPolicy.group

variable {K} {S : Finset Nat.Primes}

instance : (policyLevel K S).Normal := LevelPolicy.normal _

instance policyLevel_closed : IsClosed (policyLevel K S : Set K) :=
  LevelPolicy.closed _

theorem subtotal_le_policyLevel : subtotal K S ≤ policyLevel K S := LevelPolicy.good _

theorem mem_policyLevel {p : Nat.Primes} (hp : p ∉ S) (ω : MotionEval K p) {x : K}
    (hx : (1,x) ∈ ω.stab) : x ∈ policyLevel K S :=
  subtotal_le_policyLevel (mem_subtotal hp ω hx)

theorem policyLevel_antitone : Antitone (policyLevel K) := LevelPolicy.antitone

variable (K)

class WinningPolicy : Prop where
  cofinal (L : LieQuotient K) :
    ∃ S : Finset Nat.Primes, policyLevel K S ≤ L.proj.toMonoidHom.ker

end OAI.NumberTheory.Langlands
