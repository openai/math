module
public import OAI.NumberTheory.RankCircuits.Rich.Meet
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

namespace Obj.Sub

@[rich] theorem rich_join {D : I → NSA.Obj.{0}} [∀ i, G.Small (D i)]
    {X : I → C.Obj} {U : ∀ i, D i → (X i).Sub}
    (hx : Petit X) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => join (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  have l (i) : Legal (U i) := by rich
  simp only [join, ite_eq_left (l _)]
  rich

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
