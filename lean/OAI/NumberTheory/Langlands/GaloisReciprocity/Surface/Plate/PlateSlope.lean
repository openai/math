module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack.Polar
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Top slope extension
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate

variable {K : Sky} {S : Static} {F : Surface K S} {X : Shape K}

private theorem rigid (hp : F.Plate X) (hf : F.SlotLaw) : (F.slot X).toRack.Rigid := by
  intro A w
  obtain ⟨Z,m,_,h⟩ := hp.plate w
  refine ⟨F.into m ⊤, ?_⟩
  rw [← hf.into_push, Rack.push_top]
  exact h

private theorem bare (hp : F.Plate X) (w : (F.slot X).Cut finiteKit.unit) :
    ∃ (Z : Shape K) (m : Z.Starts X), Z.side = X.side ∧ w = F.into m ⊤ := by
  obtain ⟨Z,m,s,h⟩ := hp.plate w
  refine ⟨Z,m,s,rdist_eq_zero.mp (le_antisymm (h.trans_eq ?_) (rdist_nonneg ..))⟩
  rw [Rack.apartDist, Port.eq_bare (.left _ _), Port.eq_bare (.right _ _), rdist_self]

private theorem conc : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => (1 - x) ^ (3 / 4 : ℝ)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb he
  dsimp only
  rw [show 1 - (a • x + b • y) = a • (1-x) + b • (1-y) by
    simp only [smul_eq_mul]
    linear_combination -he]
  exact (Real.concaveOn_rpow (by norm_num) (by norm_num)).2
    (show 1 - x ∈ Set.Ici 0 from sub_nonneg.mpr hx.2)
    (show 1 - y ∈ Set.Ici 0 from sub_nonneg.mpr hy.2) ha hb he

public theorem slope (hp : F.Plate X) (hf : F.SlotLaw) (hm : 0 < X.mass)
    {c : ℝ} (hc : 0 ≤ c)
    (scalar : ∀ Z : Shape K, Z.Starts X → Z.side = X.side →
      (X.energy - c * (1 - Z.mass / X.mass) ^ (3/4 : ℝ) : ℝ) ≤ X.scalarBill Z)
    {A} (w : (F.slot X).Cut A) :
    (X.energy - c * (1 - rk w) ^ (3/4 : ℝ) : ℝ) ≤ (F.fee X).bill w := by
  refine (hp.rigid hf).polar (φ := fun x => X.energy - c * (1 - x) ^ (3/4 : ℝ)) _
    (fun _ _ => Fee.bill_nonneg _ _) ?_ hp.anchored
    ((convexOn_const X.energy (convex_Icc _ _)).sub (conc.smul hc))
    (by fun_prop (disch := norm_num)) ?_ w
  · intro A B x y
    apply (Fee.bill_submod _ _ _).trans
    rw [Fee.bill_push, Fee.bill_push]
  · intro x
    obtain ⟨Z,m,s,rfl⟩ := hp.bare x
    have e : rk (F.into m (A := finiteKit.unit) ⊤) = Z.mass / X.mass := by
      rw [eq_div_iff hm.ne', mul_comm]
      exact (hf.len_into m s _).trans hf.len_top
    rw [e]
    exact (scalar Z m s).trans (hp.scalar m s)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate
