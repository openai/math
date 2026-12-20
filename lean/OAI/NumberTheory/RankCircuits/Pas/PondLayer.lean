module
public import OAI.NumberTheory.RankCircuits.Pas.Pond

/-! Private PP² double layer tactic. -/

public section
@[expose] noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Piece.Layer
open Growth
variable {G : Scale}

def bothSmall (s : G.R) (t u : ℝˢ) : Prop := t ≼ₐ[s.val] 1 ∧ u ≼ₐ[s.val] 1

instance (s : G.R) (t : ℝˢ) : Rule (Rule.Goal (R := AlmostLE s) t) where
  Goal u x y := x ≤ y ∨ (x ≤ₐ[s] y ∧ bothSmall s t u)
  at_zero _ := Or.inl le_rfl
  up h := by
    unfold bothSmall at h
    by_cases m : t ≼ₐ[s.val] 1
    · exact Or.inr ⟨integral_ale (fun u => by rtrop only [h u]),m⟩
    · exact Or.inl (integral_le fun u => by rtrop only [m,h u])


instance (s : G.R) (t : ℝˢ) : Rule (Rule.Goal (R := AlmostEq s) t) where
  Goal u x y := x = y ∨ (x =ₐ[s] y ∧ bothSmall s t u)
  at_zero _ := Or.inl rfl
  up h := by
    unfold bothSmall at h
    by_cases m : t ≼ₐ[s.val] 1
    · exact Or.inr ⟨Rule.up (R := AlmostEq s) (fun u => by
        simp only [Rule.Goal]; rtrop only [h u]),m⟩
    · exact Or.inl (congrArg Piece.integral (Piece.ext fun u => by rtrop only [m,h u]))

instance (t : ℝˢ) : Rule (Rule.Goal (G := G) (R := LE.le) t) :=
  (inferInstance : Rule (G := G) LE.le)

instance (t : ℝˢ) : Rule (Rule.Goal (G := G) (R := Eq) t) :=
  (inferInstance : Rule (G := G) Eq)

end OAI.NumberTheory.RankCircuits.NSA.Piece.Layer

namespace OAI.NumberTheory.RankCircuits

/-- Like `layer t; layer u` but handles nesting through approximate comparisons.
`pond t u` for pondSq / chordSq / bleed linear relations reduces to
pointwise comparison on stains (twice leak cut(u+t) → cut(u), when 0<t).
When relation approximate, asks for exact relation OR (approx relation and
(t,u) moderate through this scale).
-/
scoped macro &"pond" t:ident u:ident : tactic => `(tactic|
  (merge_layers; layer_reduce; intro $t:ident
   simp -failIfUnchanged only [layer_val]
   layer $u:ident))

end OAI.NumberTheory.RankCircuits
