/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Sight

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

lemma square_neg_hom {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z U : C.Obj}
    {f : X ⟶ₕ Y} {g : Z ⟶ₕ U} {a : X ⟶ₕ Z} {b : Y ⟶ₕ U}
    (h : b.comp f = g.comp a) : b.comp (-f) = (-g).comp a := by
  ext x
  rw [Hom.comp_apply,Hom.neg_apply,Hom.comp_apply,Hom.neg_apply,
    Hom.apply_neg,← Hom.comp_apply,h,Hom.comp_apply]

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

/-- Restriction by identity pen. -/
def shrinkGlass (s t r u p) := z.refract s t r u p 1

@[legal] theorem legal_shrinkGlass : Legal z.shrinkGlass := by unfold shrinkGlass; legal

variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma shrink_sights {r u} (l : r ≤ s) (m : u ≤ t) (g : z.Hinge r u p k) :
    (z.shrinkGlass s t r u p).comp (z.sightLo s t p) =
      (z.sightLo r u p).comp (z.clipHull s r p .canon) ∧
    (z.shrinkGlass s t r u p).comp (z.sightHi s t p) =
      (z.sightHi r u p).comp (z.clipHull t u p .canon) := by
  have a := h.refract g (Rod.sends_one.mpr (h.split.joint_mono l m g.split))
    (Rod.sends_one.mpr (inf_le_inf (z.berth_mono l _) (z.berth_mono m _)))

  constructor
  · refine (a.comp h.plot_Lo).eq_of
      (g.plot_Lo.comp (z.plot_clipHull h.has h.low z.valid_canon l)) ?_
    rw [one_mul,mul_one]
    exact (Wind.sends ..).mpr (h.split.polaris_mono l m g.split _)
  · refine square_neg_hom ((a.comp h.plot_aux).eq_of
      (g.plot_aux.comp (z.plot_clipHull h.has h.high z.valid_canon m)) ?_)
    rw [one_mul,mul_one,rim_swap]
    exact (Wind.sends ..).mpr (h.split.swap.polaris_mono m l g.split.swap _)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
