module
public import OAI.NumberTheory.RankCircuits.Rich.Image
public import OAI.NumberTheory.RankCircuits.Rich.Tuple
public import OAI.NumberTheory.RankCircuits.HX.Meet

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

variable {D : I → NSA.Obj.{0}} [sm : ∀ i, G.Small (D i)]

namespace Zone
variable {A : ∀ i, D i → κ.Wire} {U : ∀ i k, C.Zone (A i k)}

@[rich] theorem rich_pi (ha : Petit A) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => pi (U i)) := by
  have hd := hu.petit_index
  have l (i) : Legal (A i) ∧ Legal (U i) := ⟨by rich,by rich⟩
  simp only [pi,ite_eq_left (l _)]
  clear l
  refine rich_zone_iff.mpr ⟨by rich,?_⟩
  change Richly U at hu
  revert U
  small_hoist D sm A with P r g
  intro U hu
  apply Wealth.pi (a := fun p => A (r p)) g U (by rich) (by rich) (by rich)
  intro J f hf k hk
  exact (rich_zone_iff.mp ((hu.pull f hf).eval (by rich))).2

end Zone
namespace Obj.Sub

@[rich] theorem rich_pi {X : ∀ i, D i → C.Obj} {U : ∀ i k, (X i k).Sub}
    (hx : Petit X) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => pi (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  unfold pi
  rich

@[rich] theorem rich_meet {X : I → C.Obj} {U : ∀ i, D i → (X i).Sub}
    (hx : Petit X) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => meet (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  unfold meet
  rich

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
