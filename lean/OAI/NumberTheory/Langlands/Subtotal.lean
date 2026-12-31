module

public import OAI.NumberTheory.Langlands.Donor

/-!
# Maximal subtotals

For P5 we can work with the maximal quotient that is good outside a specified
finite set. The key advantage (also of the conductor subtotal from axes:subtotal)
is a **common** finite exceptional set. We only need this subgroup for the
actual group of motions with evaluations; this permits the elementary definition
here without any relative Weil group parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Evaluators K]

/-- Kernel of maximal subtotal quotient. -/
def subtotal (S : Finset Nat.Primes) : Subgroup K :=
  (Subgroup.normalClosure
    {x | ∃ p ∉ S, ∃ ω : MotionEval K p, (1, x) ∈ ω.stab}).topologicalClosure

variable {K} {S : Finset Nat.Primes}

instance : (subtotal K S).Normal := Subgroup.is_normal_topologicalClosure _

instance subtotal_closed : IsClosed (subtotal K S : Set K) := isClosed_closure

theorem mem_subtotal {p : Nat.Primes} (hp : p ∉ S) (ω : MotionEval K p) {x : K}
    (hx : (1,x) ∈ ω.stab) : x ∈ subtotal K S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨p, hp, ω, hx⟩)

theorem subtotal_le {H : Subgroup K} [H.Normal] (hc : IsClosed (H : Set K))
    (h : ∀ p ∉ S, ∀ (ω : MotionEval K p) (x : K), (1,x) ∈ ω.stab → x ∈ H) :
    subtotal K S ≤ H := by
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) hc
  rintro x ⟨p,hp,ω,hx⟩
  exact h p hp ω x hx

theorem subtotal_antitone : Antitone (subtotal K) := by
  intro S T h
  refine subtotal_le subtotal_closed (fun p hp ω x hx => ?_)
  exact mem_subtotal (fun hp' => hp (h hp')) ω hx

end OAI.NumberTheory.Langlands
