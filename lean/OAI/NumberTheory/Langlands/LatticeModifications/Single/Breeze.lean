module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross

/-!
# Transport of crossing credentials to subfaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Cuisine Tide
open Projector

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J : Type} {S : Theme I} {T : Theme J}
  {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
  {b : U.Branch V} {c : Calendar x b y} {f g : Face} {m : S.Records} {n : T.Records}
  {Z : Type}

theorem plugs (f : Face) (h : (c.harbor g m n).Plugged) : (c.harbor f m n).Plugged :=
  ⟨h.whole, h.one⟩

/-- Narrow the face and optionally restrict the allowed widths. -/
theorem Leaf.cross (e : Leaf f g) {h : (c.harbor g m n).Plugged}
    {wide narrow : Qty → Prop} {r r'} (cr : Cross (Z := Z) h wide r r')
    (s : ∀ x, narrow x → wide x) : Cross (plugs f h) narrow r r' := by
  intro u a a' q w j k t wq sw ha z
  let v : (c.harbor g m n).Band := ⟨u.atRow, u.good, u.large⟩
  let t' : Strip v a a' := ⟨t.pkt, t.left, t.right⟩
  exact cr t' (s _ wq) (e.swell (m := m) sw) ha z

end OAI.NumberTheory.Langlands.LatticeModifications.Single
